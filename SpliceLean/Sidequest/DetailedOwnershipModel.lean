import SpliceLean.Daml.Prelude

/-!
# Sidequest: the detailed ownership model (DRAFT: a starting point, not agreed)

**Status.** Read `OwnershipModel.lean` first: it is the ownership model
under review, and the one to explain the lens with. This file is an
earlier, more detailed attempt, kept as a starting point for a second
refinement level. It builds and its example runs, but its design has not
been agreed, it does not yet match the high-level model in places, and
nothing is proved about it: no refinement to the high-level model and no
refinement from any registry. The `TODO`s below mark the known gaps; until
they are resolved, do not cite it as the ownership specification.

Open across the whole file:
* TODO: steps are taken by a single party; the high-level model has steps
  by several parties acting together, because executors act jointly. Align.
* TODO: state and prove that this model refines `OwnershipModel.lean`
  (balances per instrument; `delegated` = what offers and allocations can
  still move).
* TODO: decide whether `seize` belongs here or is handled separately in the
  refinements (review of 2026-12-13).

The second refinement level of the **ownership lens** (JOURNAL.md, sidequest
entry from 2026-11-10: "owner controls outflows"), between the registries
and the high-level model in `OwnershipModel.lean`. It names the token
standard's mechanisms: preapprovals, offers, allocations and batch
settlement.
What it is meant to make obvious: **a party's holdings leave it only by its
own steps, by the offers and allocations it made, or by the admin.**

One model per registry: its admin is a parameter, and it covers all of the
registry's instruments, because delivery versus payment holds only within
one registry. Expiry and deadlines are left out throughout, as are locks
and fees: they restrict steps, never widen them.

**Transfer legs.** Every step is labelled with the transfer legs it makes.
Balances change by exactly these legs, and in no other way (`Step`); the
mechanisms below only decide which legs may happen, and keep their own
state. As in token standard V2, minting is a leg from the *mint account*,
burning a leg to the *burn account*. Anybody may act for the mint account:
who may mint is the supply lens's question, not this one's. (TODO: confirm
this choice; it is what lets mint offers and mint allocations need no
special cases.)

**Mechanisms**, each its own step relation:
* *mint and burn*: a party mints to itself or burns its own holdings; the
  admin seizes any holdings (Amulet expires dust);
* *preapprovals*: a receiver, with a provider who maintains it, preapproves
  an instrument; then anybody may send it to them directly;
* *transfer offers*: a sender offers an amount to a receiver, who accepts;
* *allocations*: an account authorizes legs of a settlement, as a sender or
  a receiver, and optionally funding for further iterations. An executor
  settles a batch of allocations, exactly their legs, netted. A V1
  execution moves the single leg of one sender's fixed allocation.
-/

namespace DetailedOwnership

open Daml

/-- An instrument of the registry, by its id; the admin is the model's.
Model: one ownership model per registry -/
abbrev Instrument := String

/-- An account: a party's, or the registry's special mint and burn accounts.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Events.daml:L53-L57 -/
inductive Account where
  /-- The party's own account. -/
  | party (p : Party)
  /-- The source of mints. -/
  | mint
  /-- The target of burns. -/
  | burn
  deriving DecidableEq

/-- Party `p` may send from account `a`: its own, or the mint account.
Model: who may mint is the supply lens's question -/
def SendsFrom (p : Party) (a : Account) : Prop := a = .party p ∨ a = .mint

/-- A transfer leg: `amount` of `instrument` from `sender` to `receiver`.
Daml: splice/token-standard/splice-api-token-allocation-v2/daml/Splice/Api/Token/AllocationV2.daml:L57-L71 -/
structure Leg where
  /-- Its identifier, to tell equal legs apart. -/
  id : String
  /-- The account sending. -/
  sender : Account
  /-- The account receiving. -/
  receiver : Account
  /-- The instrument moved. -/
  instrument : Instrument
  /-- How much is moved. -/
  amount : Decimal
  deriving DecidableEq

/-- A settlement: its executors and its id.
Daml: splice/token-standard/splice-api-token-allocation-v2/daml/Splice/Api/Token/AllocationV2.daml:L38-L51 -/
structure Settlement where
  /-- The parties who may settle it. -/
  executors : List Party
  /-- Its identifier. -/
  id : String
  deriving DecidableEq

/-- An allocation: `authorizer` agrees to send or receive `legs` as part of
`settlement`. `funding`, if set, enables iterated settlement and reserves
that much per instrument for the next iteration.
Daml: splice/token-standard/splice-api-token-allocation-v2/daml/Splice/Api/Token/AllocationV2.daml:L100-L136 -/
structure Allocation where
  /-- The settlement it is for. -/
  settlement : Settlement
  /-- The account authorizing it. -/
  authorizer : Account
  /-- The legs it authorizes; `authorizer` is a side of each. -/
  legs : List Leg
  /-- `none`: settled once, with exactly `legs`. `some f`: iterated, with
  `f j` of instrument `j` reserved for the next iteration. -/
  funding : Option (Instrument → Decimal)

/-- An allocation as an executor settles it: with extra legs and the funding
to carry into the next iteration, both only for iterated allocations.
Daml: splice/token-standard/splice-api-token-allocation-v2/daml/Splice/Api/Token/AllocationV2.daml:L206-L218 -/
structure Settled where
  /-- The allocation settled. -/
  alloc : Allocation
  /-- Legs the executors add in this iteration. -/
  extra : List Leg
  /-- Funding for the next iteration, if there is one. -/
  next : Option (Instrument → Decimal)

/-- The abstract state: balances, plus one part per mechanism.
Model: the detailed ownership model of the sidequest (JOURNAL.md, 2026-11-10) -/
structure State where
  /-- The total amount of each party's holdings of each instrument, locked
  or not. -/
  balance : Party × Instrument → Decimal
  /-- Preapprovals, by receiver, instrument and provider. -/
  preapproved : Party × Instrument × Party → Bool
  /-- What each sender offered to each receiver, not yet accepted or
  cancelled. -/
  offered : Account × Party × Instrument → Decimal
  /-- The allocations not yet settled or cancelled. -/
  allocations : List Allocation

/-- The initial state: nothing held, nothing agreed.
Model: the detailed ownership model of the sidequest -/
def State.init : State := ⟨fun _ => 0, fun _ => false, fun _ => 0, []⟩

/-- Add `a` to the entry for `k`.
Model: the detailed ownership model of the sidequest -/
def credit {α : Type} [DecidableEq α] (f : α → Decimal) (k : α) (a : Decimal) : α → Decimal :=
  fun k' => if k' = k then f k' + a else f k'

/-- Add `x` of instrument `i` to account `a`; the mint and burn accounts
hold no balance.
Model: the detailed ownership model of the sidequest -/
def creditAccount (b : Party × Instrument → Decimal) (a : Account) (i : Instrument)
    (x : Decimal) : Party × Instrument → Decimal :=
  match a with
  | .party p => credit b (p, i) x
  | _ => b

/-- Apply the legs: each moves its amount from its sender to its receiver.
Model: the detailed ownership model of the sidequest -/
def moveAll (b : Party × Instrument → Decimal) : List Leg → Party × Instrument → Decimal
  | [] => b
  | l :: ls =>
    moveAll (creditAccount (creditAccount b l.sender l.instrument (-l.amount))
      l.receiver l.instrument l.amount) ls

/-- What account `a` sends of instrument `j` in the legs, net of what it
receives.
Model: the detailed ownership model of the sidequest -/
def netOut (a : Account) (j : Instrument) : List Leg → Decimal
  | [] => 0
  | l :: ls =>
    (if l.sender = a ∧ l.instrument = j then l.amount else 0) -
    (if l.receiver = a ∧ l.instrument = j then l.amount else 0) + netOut a j ls

/-- The allocation for the next iteration, if the executors carry one
forward: no legs, the given funding.
Model: the detailed ownership model of the sidequest -/
def Settled.nextAlloc (f : Settled) : List Allocation :=
  match f.next with
  | some g => [{ f.alloc with legs := [], funding := some g }]
  | none => []

/-! ## Mint and burn -/

/-- Mint and burn steps of the registry administered by `admin`: from the
first state to the last, taken by the party, making the legs.
Model: the detailed ownership model of the sidequest -/
inductive MintBurnStep (admin : Party) : State → Party → List Leg → State → Prop
  /-- Party `p` mints to itself. -/
  | mint (s : State) (p : Party) (l : Leg)
      (hs : l.sender = .mint) (hr : l.receiver = .party p) :
      MintBurnStep admin s p [l] s
  /-- Party `p` burns its own holdings. -/
  | burn (s : State) (p : Party) (l : Leg)
      (hs : l.sender = .party p) (hr : l.receiver = .burn) :
      MintBurnStep admin s p [l] s
  /-- The admin seizes any holdings: burns them, or takes them itself.
  TODO: keep here or move into the refinements (see the file header). -/
  | seize (s : State) (l : Leg) (hr : l.receiver = .burn ∨ l.receiver = .party admin) :
      MintBurnStep admin s admin [l] s

/-! ## Preapprovals -/

/-- Preapproval steps.
Model: the detailed ownership model of the sidequest -/
inductive PreapprovalStep (admin : Party) : State → Party → List Leg → State → Prop
  /-- Receiver `r` preapproves instrument `i`, maintained by provider `v`.
  TODO: in Amulet the provider signs too
  (`_refs/splice/daml/splice-amulet/daml/Splice/AmuletRules.daml` L2173);
  with multi-party steps, require both. -/
  | preapprove (s : State) (r : Party) (i : Instrument) (v : Party) :
      PreapprovalStep admin s r []
        { s with preapproved := fun k => if k = (r, i, v) then true else s.preapproved k }
  /-- The admin, the receiver or the provider cancels a preapproval. -/
  | cancel (s : State) (p r : Party) (i : Instrument) (v : Party)
      (hp : p = admin ∨ p = r ∨ p = v) :
      PreapprovalStep admin s p []
        { s with preapproved := fun k => if k = (r, i, v) then false else s.preapproved k }
  /-- Party `p` sends to a receiver who preapproved the instrument. -/
  | transfer (s : State) (p r v : Party) (l : Leg) (ha : 0 ≤ l.amount)
      (hs : SendsFrom p l.sender) (hr : l.receiver = .party r)
      (hpre : s.preapproved (r, l.instrument, v) = true) :
      PreapprovalStep admin s p [l] s

/-! ## Transfer offers -/

/-- Transfer offer steps.
Model: the detailed ownership model of the sidequest -/
inductive OfferStep (admin : Party) : State → Party → List Leg → State → Prop
  /-- Party `p` offers `a` of `i` from `sender` to receiver `r`. -/
  | offer (s : State) (p : Party) (sender : Account) (r : Party) (i : Instrument)
      (a : Decimal) (ha : 0 ≤ a) (hs : SendsFrom p sender) :
      OfferStep admin s p [] { s with offered := credit s.offered (sender, r, i) a }
  /-- Receiver `r` accepts part of an offer to it. -/
  | accept (s : State) (r : Party) (l : Leg) (ha : 0 ≤ l.amount)
      (hr : l.receiver = .party r) (hle : l.amount ≤ s.offered (l.sender, r, l.instrument)) :
      OfferStep admin s r [l]
        { s with offered := credit s.offered (l.sender, r, l.instrument) (-l.amount) }
  /-- The admin, the sender or the receiver cancels `a` of an offer. -/
  | cancel (s : State) (p : Party) (sender : Account) (r : Party) (i : Instrument)
      (hp : p = admin ∨ SendsFrom p sender ∨ p = r)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.offered (sender, r, i)) :
      OfferStep admin s p [] { s with offered := credit s.offered (sender, r, i) (-a) }

/-! ## Allocations -/

/-- Allocation steps.
Model: the detailed ownership model of the sidequest -/
inductive AllocationStep (admin : Party) : State → Party → List Leg → State → Prop
  /-- Party `p` allocates for an account it may send from: legs of which
  that account is a side, and optional funding. -/
  | allocate (s : State) (p : Party) (a : Allocation) (hp : SendsFrom p a.authorizer)
      (hlegs : ∀ l ∈ a.legs, 0 ≤ l.amount ∧ (l.sender = a.authorizer ∨ l.receiver = a.authorizer))
      (hfund : ∀ g, a.funding = some g → ∀ j, 0 ≤ g j) :
      AllocationStep admin s p [] { s with allocations := a :: s.allocations }
  /-- The admin, the authorizer or an executor cancels an allocation.
  TODO: check per API version who may cancel: V1 needs executor, sender
  and receiver together (`allocationControllers`); align with joint
  executors in the high-level model. -/
  | cancel (s : State) (p : Party) (a : Allocation) (rest : List Allocation)
      (hp : p = admin ∨ SendsFrom p a.authorizer ∨ p ∈ a.settlement.executors)
      (hperm : s.allocations.Perm (a :: rest)) :
      AllocationStep admin s p [] { s with allocations := rest }
  /-- An executor of settlement `i` settles the allocations `fs` of `i` by
  making the legs `ls`: exactly the legs of the allocations, each sender
  side allocated (receiving needs no allocation). Iterated allocations may
  add extra legs and carry funding forward, within what the authorizer
  reserved; balances are checked after all legs, so amounts net out.
  TODO: all executors should act jointly, as in the high-level model, not
  one. TODO: the iteration bound `hfund` is a guess at what V2
  implementations allow; check it against TestTokenV2, Amulet and the DA
  registry. TODO: receiving needs no allocation here, although V2 batches
  check receiver sides (created as receipt allocations by the receiver);
  decide whether to model them. -/
  | settle (s : State) (p : Party) (i : Settlement) (hp : p ∈ i.executors)
      (fs : List Settled) (rest : List Allocation) (ls : List Leg)
      (hperm : s.allocations.Perm (fs.map (·.alloc) ++ rest))
      (hset : ∀ f ∈ fs, f.alloc.settlement = i)
      (hfixed : ∀ f ∈ fs, f.alloc.funding = none → f.extra = [] ∧ f.next = none)
      (hextra : ∀ f ∈ fs, ∀ l ∈ f.extra,
        0 ≤ l.amount ∧ (l.sender = f.alloc.authorizer ∨ l.receiver = f.alloc.authorizer))
      (hnext : ∀ f ∈ fs, ∀ g, f.next = some g → ∀ j, 0 ≤ g j)
      (hfund : ∀ f ∈ fs, ∀ g, f.alloc.funding = some g → ∀ j,
        netOut f.alloc.authorizer j (f.alloc.legs ++ f.extra) +
          (match f.next with | some g' => g' j | none => 0) ≤
        max (netOut f.alloc.authorizer j f.alloc.legs) 0 + g j)
      (hnodup : ls.Nodup)
      (hexact : ∀ f ∈ fs, ∀ l ∈ f.alloc.legs ++ f.extra, l ∈ ls)
      (hsent : ∀ l ∈ ls, ∃ f ∈ fs, f.alloc.authorizer = l.sender ∧ l ∈ f.alloc.legs ++ f.extra) :
      AllocationStep admin s p ls
        { s with allocations := rest ++ fs.flatMap Settled.nextAlloc }
  /-- V1 execution: an executor makes the single leg of one sender's fixed
  allocation.
  TODO: Daml's `Allocation_ExecuteTransfer` needs the executor, the sender
  and the receiver together
  (`_refs/splice/token-standard/splice-api-token-allocation-v1/daml/Splice/Api/Token/AllocationV1.daml`
  L100-L102); require them once steps have several actors. -/
  | executeV1 (s : State) (p : Party) (a : Allocation) (l : Leg) (rest : List Allocation)
      (hp : p ∈ a.settlement.executors)
      (hv1 : a.legs = [l] ∧ a.authorizer = l.sender ∧ a.funding = none)
      (hperm : s.allocations.Perm (a :: rest)) :
      AllocationStep admin s p [l] { s with allocations := rest }

/-! ## The model -/

/-- A step of one mechanism.
Model: the detailed ownership model of the sidequest -/
inductive MechanismStep (admin : Party) (s : State) (p : Party) (ls : List Leg) (s' : State) : Prop
  | mintBurn (h : MintBurnStep admin s p ls s')
  | preapproval (h : PreapprovalStep admin s p ls s')
  | offer (h : OfferStep admin s p ls s')
  | allocation (h : AllocationStep admin s p ls s')

/-- A step of the model, taken by `p` and making the legs `ls`: a step of
one mechanism, which leaves the balances alone, followed by the legs, which
must leave every balance non-negative.
Model: the detailed ownership model of the sidequest -/
inductive Step (admin : Party) (s : State) (p : Party) (ls : List Leg) : State → Prop
  | mk (t : State) (h : MechanismStep admin s p ls t)
      (hbal : ∀ k, 0 ≤ moveAll s.balance ls k) :
      Step admin s p ls { t with balance := moveAll s.balance ls }

/-- The states reachable from `State.init` by steps of any parties.
Model: the detailed ownership model of the sidequest -/
inductive Reachable (admin : Party) : State → Prop
  | init : Reachable admin State.init
  | step {s s' : State} {p : Party} {ls : List Leg} :
      Reachable admin s → Step admin s p ls s' → Reachable admin s'

/-- Not vacuous: delivery versus payment. Alice and bob mint 5 USD and
2 GLD; each allocates its sending leg to carol's settlement, and carol
settles both.
TODO: add examples of an iterated settlement and of netting; neither is
exercised yet. -/
example : ∃ s, Reachable "reg" s ∧
    s.balance ("alice", "USD") = 2 ∧ s.balance ("bob", "USD") = 3 ∧
    s.balance ("alice", "GLD") = 2 ∧ s.balance ("bob", "GLD") = 0 ∧
    s.allocations = [] := by
  let i : Settlement := ⟨["carol"], "trade"⟩
  let usd : Leg := ⟨"usd", .party "alice", .party "bob", "USD", 3⟩
  let gld : Leg := ⟨"gld", .party "bob", .party "alice", "GLD", 2⟩
  let aUsd : Allocation := ⟨i, .party "alice", [usd], none⟩
  let aGld : Allocation := ⟨i, .party "bob", [gld], none⟩
  have h1 := Reachable.step (admin := "reg") Reachable.init
    (Step.mk (p := "alice") (ls := [⟨"m1", .mint, .party "alice", "USD", 5⟩]) _
      (.mintBurn (.mint _ _ _ rfl rfl))
      (by intro k; simp [moveAll, creditAccount, credit, State.init]; grind))
  have h2 := Reachable.step h1
    (Step.mk (p := "bob") (ls := [⟨"m2", .mint, .party "bob", "GLD", 2⟩]) _
      (.mintBurn (.mint _ _ _ rfl rfl))
      (by intro k; simp [moveAll, creditAccount, credit, State.init]; grind))
  have h3 := Reachable.step h2 (Step.mk (p := "alice") (ls := []) _
      (.allocation (.allocate _ _ aUsd (by simp [SendsFrom, aUsd])
        (by simp [aUsd, usd]; grind) (by simp [aUsd])))
      (by intro k; simp [moveAll, creditAccount, credit, State.init]; grind))
  have h4 := Reachable.step h3 (Step.mk (p := "bob") (ls := []) _
      (.allocation (.allocate _ _ aGld (by simp [SendsFrom, aGld])
        (by simp [aGld, gld]; grind) (by simp [aGld])))
      (by intro k; simp [moveAll, creditAccount, credit, State.init]; grind))
  have h5 := Reachable.step h4 (Step.mk (p := "carol") (ls := [usd, gld]) _
      (.allocation (.settle _ _ i (by simp [i]) [⟨aGld, [], none⟩, ⟨aUsd, [], none⟩] []
        [usd, gld] (by simp [State.init])
        (by simp [aGld, aUsd]) (by simp) (by simp) (by simp) (by simp [aGld, aUsd])
        (by simp [usd, gld]) (by simp [aGld, aUsd]) (by simp [aGld, aUsd, usd, gld])))
      (by intro k; simp [moveAll, creditAccount, credit, State.init, usd, gld]; grind))
  refine ⟨_, h5, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [moveAll, creditAccount, credit, State.init, usd, gld, Settled.nextAlloc] <;> grind

end DetailedOwnership
