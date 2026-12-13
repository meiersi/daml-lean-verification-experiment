import SpliceLean.Daml.Prelude

/-!
# Sidequest: an abstract model of ownership (PROPOSAL, awaiting review)

The model that token registries should refine for the **ownership lens**
(JOURNAL.md, sidequest entry from 2026-11-10: "owner controls outflows").
What it is meant to make obvious: **a party's balance falls only by its own
steps, by an offer it made being accepted, by the executors of a settlement
it allocated to, or by the admin.** It is the supply model's sibling
(`SupplyModel.lean`): one model per instrument, the admin is a parameter,
and each step is taken by one party.

**State.**
* `balance p`: the total amount of `p`'s holdings, locked or not;
* `offered (o, r)`: what owner `o` offered to receiver `r`, not yet accepted
  or cancelled;
* `allocated (i, o)`: what owner `o` allocated to settlement `i`, not yet
  settled or cancelled.

**Steps:**
* `credit`: anybody credits any party. Inflows are the supply lens's
  concern, so this lens leaves them free;
* `burn`: a party burns part of its own balance (with `credit`, a direct
  transfer);
* `offer`: an owner offers an amount to a receiver;
* `accept`: the receiver takes part of an offer;
* `cancelOffer`: the admin, the owner or the receiver cancels part of an
  offer (withdraw, reject, expire);
* `allocate`: an owner allocates an amount to a settlement;
* `settle`: an executor of a settlement moves allocated amounts from owners
  to any receivers, as one step;
* `cancelAllocation`: the admin, the owner or an executor cancels part of an
  allocation;
* `seize`: the admin takes part of any balance (Amulet: expiring dust; the
  DA registry: `Holding_ForceTransfer`).

So in a step by `q`, a balance `p ≠ q` falls only by `accept`, when `q` is
the receiver of `p`'s offer, by `settle`, when `q` is an executor of a
settlement `p` allocated to, or by `seize`, when `q` is the admin; and each
time by no more than `p` offered or allocated, or for `seize` holds. Locks
restrict owners, not outflows, so the model leaves them out: an owner may
spend what it offered or allocated, and moving it needs the balance.
-/

namespace Ownership

open Daml

/-- A settlement: its executors and its id. An allocation names the
settlement, and so the executors who may settle it.
Daml: splice/token-standard/splice-api-token-allocation-v2/daml/Splice/Api/Token/AllocationV2.daml:L38-L51 -/
structure Settlement where
  /-- The parties who may settle it. -/
  executors : List Party
  /-- Its identifier. -/
  id : String
  deriving DecidableEq

/-- The abstract state: balances, offers and allocations.
Model: the ownership model of the sidequest (JOURNAL.md, 2026-11-10) -/
structure State where
  /-- The total amount of each party's holdings, locked or not. -/
  balance : Party → Decimal
  /-- What each owner offered to each receiver, not yet accepted or
  cancelled. -/
  offered : Party × Party → Decimal
  /-- What each owner allocated to each settlement, not yet settled or
  cancelled. -/
  allocated : Settlement × Party → Decimal

/-- The initial state: no holdings, no offers, no allocations.
Model: the ownership model of the sidequest -/
def State.init : State := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- Add `a` to the entry for `k`.
Model: the ownership model of the sidequest -/
def credit {α : Type} [DecidableEq α] (f : α → Decimal) (k : α) (a : Decimal) : α → Decimal :=
  fun k' => if k' = k then f k' + a else f k'

/-- Settle each leg `(o, r, a)` of settlement `i`: move `a` from `o`'s
balance and `o`'s allocation to `i`, to `r`'s balance.
Model: the ownership model of the sidequest -/
def settleLegs (i : Settlement) (s : State) : List (Party × Party × Decimal) → State
  | [] => s
  | (o, r, a) :: ls =>
    settleLegs i { s with balance := credit (credit s.balance o (-a)) r a,
                          allocated := credit s.allocated (i, o) (-a) } ls

/-- One step of the model for the instrument administered by `admin`: from
the first state to the last, taken by the party in the middle.
Model: the ownership model of the sidequest -/
inductive Step (admin : Party) : State → Party → State → Prop
  /-- Anybody credits `a` to party `q`. -/
  | credit (s : State) (p q : Party) (a : Decimal) (ha : 0 ≤ a) :
      Step admin s p { s with balance := credit s.balance q a }
  /-- Party `p` burns `a` of its own balance. -/
  | burn (s : State) (p : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.balance p) :
      Step admin s p { s with balance := credit s.balance p (-a) }
  /-- Owner `o` offers `a` to receiver `r`. -/
  | offer (s : State) (o r : Party) (a : Decimal) (ha : 0 ≤ a) :
      Step admin s o { s with offered := credit s.offered (o, r) a }
  /-- Receiver `r` accepts `a` of what `o` offered it. -/
  | accept (s : State) (o r : Party) (a : Decimal) (ha : 0 ≤ a)
      (hle : a ≤ s.offered (o, r)) (hbal : a ≤ s.balance o) :
      Step admin s r { s with balance := credit (credit s.balance o (-a)) r a,
                              offered := credit s.offered (o, r) (-a) }
  /-- The admin, the owner `o` or the receiver `r` cancels `a` of what `o`
  offered to `r`. -/
  | cancelOffer (s : State) (p o r : Party) (hp : p = admin ∨ p = o ∨ p = r)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.offered (o, r)) :
      Step admin s p { s with offered := credit s.offered (o, r) (-a) }
  /-- Owner `o` allocates `a` to settlement `i`. -/
  | allocate (s : State) (o : Party) (i : Settlement) (a : Decimal) (ha : 0 ≤ a) :
      Step admin s o { s with allocated := credit s.allocated (i, o) a }
  /-- An executor of settlement `i` settles the legs `ls`: amount `a` from
  owner `o` to receiver `r`, for each `(o, r, a)`, within allocations and
  balances after all legs. -/
  | settle (s : State) (p : Party) (i : Settlement) (hp : p ∈ i.executors)
      (ls : List (Party × Party × Decimal)) (ha : ∀ l ∈ ls, 0 ≤ l.2.2)
      (halloc : ∀ o, 0 ≤ (settleLegs i s ls).allocated (i, o))
      (hbal : ∀ q, 0 ≤ (settleLegs i s ls).balance q) :
      Step admin s p (settleLegs i s ls)
  /-- The admin, the owner `o` or an executor of `i` cancels `a` of what `o`
  allocated to `i`. -/
  | cancelAllocation (s : State) (p o : Party) (i : Settlement)
      (hp : p = admin ∨ p = o ∨ p ∈ i.executors)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.allocated (i, o)) :
      Step admin s p { s with allocated := credit s.allocated (i, o) (-a) }
  /-- The admin takes `a` of party `q`'s balance. -/
  | seize (s : State) (q : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.balance q) :
      Step admin s admin { s with balance := credit s.balance q (-a) }

/-- The states reachable from `State.init` by steps of any parties.
Model: the ownership model of the sidequest -/
inductive Reachable (admin : Party) : State → Prop
  | init : Reachable admin State.init
  | step {s s' : State} {p : Party} : Reachable admin s → Step admin s p s' → Reachable admin s'

/-- Not vacuous: alice gets 5 and allocates 3 to a settlement executed by
carol, who settles them to bob. -/
example : ∃ s, Reachable "dso" s ∧
    s.balance "alice" = 2 ∧ s.balance "bob" = 3 ∧
    s.allocated (⟨["carol"], "trade"⟩, "alice") = 0 := by
  have h1 := Reachable.step Reachable.init
    (Step.credit (admin := "dso") State.init "dso" "alice" 5 (by grind))
  have h2 := Reachable.step h1 (Step.allocate _ "alice" ⟨["carol"], "trade"⟩ 3 (by grind))
  have h3 := Reachable.step h2 (Step.settle _ "carol" ⟨["carol"], "trade"⟩ (by simp)
    [("alice", "bob", 3)] (by simp; grind)
    (by intro o; simp [settleLegs, credit, State.init]; grind)
    (by intro q; simp [settleLegs, credit, State.init]; grind))
  refine ⟨_, h3, ?_, ?_, ?_⟩ <;> simp [settleLegs, credit, State.init] <;> grind

end Ownership
