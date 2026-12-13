import SpliceLean.Daml.Prelude

/-!
# Sidequest: an abstract model of ownership (PROPOSAL, awaiting review)

The model that token registries should refine for the **ownership lens**
(JOURNAL.md, sidequest entry from 2026-11-10: "owner controls outflows").
What it is meant to make obvious: **a party's holdings leave it only by its
own steps, by the mechanisms it agreed to, or by the admin.**

One model per registry: its admin is a parameter, and it covers all of the
registry's instruments, because delivery versus payment holds only within
one registry. Each step is taken by one party.

The model is a small **core** plus four **mechanisms**, each its own step
relation. Every mechanism touches only the balances and its own part of the
state, and moves holdings only from owners who agreed to it there:

* *core*: `mint` (anybody: inflows are the supply lens's concern), `burn`
  (one's own holdings), `seize` (the admin; Amulet expires dust, the DA
  registry has `Holding_ForceTransfer`);
* *preapprovals*: a receiver preapproves an instrument; then any owner may
  transfer it to them directly;
* *transfer offers*: an owner offers an amount to a receiver, who accepts;
* *fixed settlement*: an owner allocates one exact leg to a settlement; an
  executor settles allocated legs of that settlement exactly, as one step
  (V1 allocations). Receiving needs no allocation;
* *iterated settlement*: an owner funds a settlement; its executors move
  funded amounts to receivers they choose, as often as the funding lasts.

Locks, deadlines and fees are left out: they restrict steps, never widen
them.
-/

namespace Ownership

open Daml

/-- An instrument of the registry, by its id; the admin is the model's.
Model: one ownership model per registry -/
abbrev Instrument := String

/-- A settlement: its executors and its id.
Daml: splice/token-standard/splice-api-token-allocation-v2/daml/Splice/Api/Token/AllocationV2.daml:L38-L51 -/
structure Settlement where
  /-- The parties who may settle it. -/
  executors : List Party
  /-- Its identifier. -/
  id : String
  deriving DecidableEq

/-- A transfer leg: `amount` of `instrument` from `sender` to `receiver`.
Daml: splice/token-standard/splice-api-token-allocation-v1/daml/Splice/Api/Token/AllocationV1.daml:L52-L61 -/
structure Leg where
  /-- Whose holdings are moved. -/
  sender : Party
  /-- Who receives them. -/
  receiver : Party
  /-- The instrument moved. -/
  instrument : Instrument
  /-- How much is moved. -/
  amount : Decimal
  deriving DecidableEq

/-- The abstract state: balances, plus one part per mechanism.
Model: the ownership model of the sidequest (JOURNAL.md, 2026-11-10) -/
structure State where
  /-- The total amount of each party's holdings of each instrument, locked
  or not. -/
  balance : Party × Instrument → Decimal
  /-- Preapprovals: which receivers accept which instruments directly. -/
  preapproved : Party × Instrument → Bool
  /-- Transfer offers: what each owner offered to each receiver, not yet
  accepted or cancelled. -/
  offered : Party × Party × Instrument → Decimal
  /-- Fixed settlement: the legs allocated to each settlement, not yet
  settled or cancelled. -/
  allocations : List (Settlement × Leg)
  /-- Iterated settlement: what each owner funded each settlement with, not
  yet settled or cancelled. -/
  funding : Settlement × Party × Instrument → Decimal

/-- The initial state: nothing held, nothing agreed.
Model: the ownership model of the sidequest -/
def State.init : State := ⟨fun _ => 0, fun _ => false, fun _ => 0, [], fun _ => 0⟩

/-- Add `a` to the entry for `k`.
Model: the ownership model of the sidequest -/
def credit {α : Type} [DecidableEq α] (f : α → Decimal) (k : α) (a : Decimal) : α → Decimal :=
  fun k' => if k' = k then f k' + a else f k'

/-- Move each leg's amount from its sender to its receiver.
Model: the ownership model of the sidequest -/
def moveAll (b : Party × Instrument → Decimal) : List Leg → Party × Instrument → Decimal
  | [] => b
  | l :: ls =>
    moveAll (credit (credit b (l.sender, l.instrument) (-l.amount))
      (l.receiver, l.instrument) l.amount) ls

/-- Take each leg's amount from its sender's funding of settlement `i`.
Model: the ownership model of the sidequest -/
def spendAll (i : Settlement) (f : Settlement × Party × Instrument → Decimal) :
    List Leg → Settlement × Party × Instrument → Decimal
  | [] => f
  | l :: ls => spendAll i (credit f (i, l.sender, l.instrument) (-l.amount)) ls

/-! ## Core -/

/-- Core steps of the registry administered by `admin`, taken by the party
in the middle.
Model: the ownership model of the sidequest -/
inductive MintBurnStep (admin : Party) : State → Party → State → Prop
  /-- Owner mints `a` of `k.2` for party `k.1`. -/
  | mint (s : State) (p : Party) (k : Party × Instrument) (a : Decimal) (ha : 0 ≤ a) :
      CoreStep admin s p { s with balance := credit s.balance k a }
  /-- Party `p` burns `a` of its holdings of `i`. -/
  | burn (s : State) (p : Party) (i : Instrument) (a : Decimal) (ha : 0 ≤ a)
      (hle : a ≤ s.balance (p, i)) :
      CoreStep admin s p { s with balance := credit s.balance (p, i) (-a) }
  /-- The admin takes `a` of `k.1`'s holdings of `k.2`. -/
  | seize (s : State) (k : Party × Instrument) (a : Decimal) (ha : 0 ≤ a)
      (hle : a ≤ s.balance k) :
      CoreStep admin s admin { s with balance := credit s.balance k (-a) }

/-! ## Preapprovals -/

/-- Preapproval steps.
Model: the ownership model of the sidequest -/
inductive PreapprovalStep (admin : Party) : State → Party → State → Prop
  /-- Receiver `r` preapproves instrument `i`. -/
  | preapprove (s : State) (r : Party) (i : Instrument) :
      PreapprovalStep admin s r
        { s with preapproved := fun k => if k = (r, i) then true else s.preapproved k }
  /-- The receiver or the admin cancels `r`'s preapproval of `i`.
  Amulet will need a preapproval maintainer that is also allowed to cancel the preapproval.
  -/
  | cancel (s : State) (p r : Party) (i : Instrument) (hp : p = admin ∨ p = r) :
      PreapprovalStep admin s p
        { s with preapproved := fun k => if k = (r, i) then false else s.preapproved k }
  /-- Owner `o` transfers `a` of `i` to `r`, who preapproved `i`. -/
  | transfer (s : State) (o r : Party) (i : Instrument) (a : Decimal) (ha : 0 ≤ a)
      (hpre : s.preapproved (r, i) = true) (hle : a ≤ s.balance (o, i)) :
      PreapprovalStep admin s o { s with balance := moveAll s.balance [⟨o, r, i, a⟩] }
/-- This representation as a list of transfer legs is very valuable.
Let's consider how to add the transfers that happened also as a lable to the transition.
-/


/-! ## Transfer offers -/

/-- Transfer offer steps.
Model: the ownership model of the sidequest -/
inductive OfferStep (admin : Party) : State → Party → State → Prop
  /-- Owner `o` offers `a` of `i` to receiver `r`. -/
  | offer (s : State) (o r : Party) (i : Instrument) (a : Decimal) (ha : 0 ≤ a) :
      OfferStep admin s o { s with offered := credit s.offered (o, r, i) a }
  /-- Receiver `r` accepts `a` of what `o` offered it of `i`. -/
  | accept (s : State) (o r : Party) (i : Instrument) (a : Decimal) (ha : 0 ≤ a)
      (hle : a ≤ s.offered (o, r, i)) (hbal : a ≤ s.balance (o, i)) :
      OfferStep admin s r { s with balance := moveAll s.balance [⟨o, r, i, a⟩],
                                   offered := credit s.offered (o, r, i) (-a) }
  /-- The admin, the owner or the receiver cancels `a` of the offer. -/
  | cancel (s : State) (p o r : Party) (i : Instrument) (hp : p = admin ∨ p = o ∨ p = r)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.offered (o, r, i)) :
      OfferStep admin s p { s with offered := credit s.offered (o, r, i) (-a) }

/-! ## Fixed settlement -/

/-- Fixed settlement steps.
Model: the ownership model of the sidequest -/
inductive FixedAllocationStep (admin : Party) : State → Party → State → Prop
  /-- The sender of leg `l` allocates it to settlement `i`. -/
  | allocate (s : State) (i : Settlement) (l : Leg) (ha : 0 ≤ l.amount) :
      FixedStep admin s l.sender { s with allocations := (i, l) :: s.allocations }
  /-- The admin, the sender or an executor cancels an allocation. -/
  | cancel (s : State) (p : Party) (i : Settlement) (l : Leg) (rest : List (Settlement × Leg))
      (hp : p = admin ∨ p = l.sender ∨ p ∈ i.executors)
      (hperm : s.allocations.Perm ((i, l) :: rest)) :
      FixedStep admin s p { s with allocations := rest }
  /-- An executor of settlement `i` settles the legs `ls`, all allocated to
  `i`, exactly and together. -/
  | settle (s : State) (p : Party) (i : Settlement) (hp : p ∈ i.executors)
      (ls : List Leg) (rest : List (Settlement × Leg))
      (hperm : s.allocations.Perm (ls.map (i, ·) ++ rest))
      (hbal : ∀ k, 0 ≤ moveAll s.balance ls k) :
      FixedStep admin s p { s with balance := moveAll s.balance ls, allocations := rest }

/-! ## Iterated settlement -/

/-- Iterated settlement steps.
Model: the ownership model of the sidequest -/
inductive IteratedAllocationStep (admin : Party) : State → Party → State → Prop
  /-- Owner `o` funds settlement `i` with `a` of `j`. -/
  | fund (s : State) (o : Party) (i : Settlement) (j : Instrument) (a : Decimal) (ha : 0 ≤ a) :
      IteratedStep admin s o { s with funding := credit s.funding (i, o, j) a }
  /-- The admin, the owner or an executor cancels `a` of `o`'s funding. -/
  | cancel (s : State) (p o : Party) (i : Settlement) (j : Instrument)
      (hp : p = admin ∨ p = o ∨ p ∈ i.executors)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.funding (i, o, j)) :
      IteratedStep admin s p { s with funding := credit s.funding (i, o, j) (-a) }
  /-- An executor of settlement `i` moves the legs `ls`, each from its
  sender's funding of `i`, together.

AFAIS,  The settlement steps of fixed and iterated allocations must happen together ,
as they can be mixed in a batch settlement.

What we should distinguish is the call to a v1 settlement which can only move
exactly one leg that was approved by the sender.

  -/
  | settle (s : State) (p : Party) (i : Settlement) (hp : p ∈ i.executors)
      (ls : List Leg) (ha : ∀ l ∈ ls, 0 ≤ l.amount)
      (hfund : ∀ k, 0 ≤ spendAll i s.funding ls k)
      (hbal : ∀ k, 0 ≤ moveAll s.balance ls k) :
      IteratedStep admin s p { s with balance := moveAll s.balance ls,
                                      funding := spendAll i s.funding ls }

/-! ## The model -/

/-- A step of the model: a core step or a step of one mechanism.

Question: how is the balance of the core model connected to the steps of the mechanisms?

Model: the ownership model of the sidequest -/
inductive Step (admin : Party) (s : State) (p : Party) (s' : State) : Prop
  | core (h : CoreStep admin s p s')
  | preapproval (h : PreapprovalStep admin s p s')
  | offer (h : OfferStep admin s p s')
  | fixed (h : FixedStep admin s p s')
  | iterated (h : IteratedStep admin s p s')

/-- The states reachable from `State.init` by steps of any parties.
Model: the ownership model of the sidequest -/
inductive Reachable (admin : Party) : State → Prop
  | init : Reachable admin State.init
  | step {s s' : State} {p : Party} : Reachable admin s → Step admin s p s' → Reachable admin s'

/-- Not vacuous: delivery versus payment. Alice holds 5 USD and bob 2 GLD;
each allocates a leg to carol's settlement, and carol settles both. -/
example : ∃ s, Reachable "reg" s ∧
    s.balance ("alice", "USD") = 2 ∧ s.balance ("bob", "USD") = 3 ∧
    s.balance ("alice", "GLD") = 2 ∧ s.balance ("bob", "GLD") = 0 ∧
    s.allocations = [] := by
  let i : Settlement := ⟨["carol"], "trade"⟩
  let usd : Leg := ⟨"alice", "bob", "USD", 3⟩
  let gld : Leg := ⟨"bob", "alice", "GLD", 2⟩
  have h1 := Reachable.step Reachable.init
    (.core (CoreStep.mint (admin := "reg") State.init "reg" ("alice", "USD") 5 (by grind)))
  have h2 := Reachable.step h1 (.core (CoreStep.mint _ "reg" ("bob", "GLD") 2 (by grind)))
  have h3 := Reachable.step h2 (.fixed (FixedStep.allocate _ i usd (by simp [usd]; grind)))
  have h4 := Reachable.step h3 (.fixed (FixedStep.allocate _ i gld (by simp [gld]; grind)))
  have h5 := Reachable.step h4 (.fixed (FixedStep.settle _ "carol" i (by simp [i])
    [gld, usd] [] (by simp [State.init])
    (by intro k; simp [moveAll, credit, State.init, usd, gld]; grind)))
  refine ⟨_, h5, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [moveAll, credit, State.init, usd, gld] <;> grind

end Ownership
