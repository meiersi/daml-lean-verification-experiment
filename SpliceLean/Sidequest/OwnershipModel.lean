import SpliceLean.Daml.Prelude

/-!
# Sidequest: an abstract model of ownership (PROPOSAL, awaiting review)

The model that token registries should refine for the **ownership lens**
(JOURNAL.md, sidequest entry from 2026-11-10: "owner controls outflows").
What it is meant to make obvious: **a party's balance falls only by its own
steps, by the executors it delegated to, within what it delegated, or by
the admin.** It is the supply model's sibling (`SupplyModel.lean`): one
model per instrument, the admin is a parameter, and each step is taken by
one party. The token standard's mechanisms are spelled out one level down,
in `DetailedOwnershipModel.lean`.

**State.**
* `balance p`: the total amount of `p`'s holdings, locked or not;
* `delegated (i, o)`: what owner `o` put under the control of the executors
  of settlement `i`, not yet spent or returned.

**Steps:**
* `credit`: anybody credits any party. Inflows are not this lens's concern:
  the supply lens says who may create value;
* `debit`: a party debits its own balance (with `credit`, a transfer);
* `delegate`: an owner delegates control over an amount to the executors of
  a settlement (an allocation; a transfer offer is a delegation to its
  receiver);
* `spend`: an executor debits an owner's balance, within what the owner
  delegated to the settlement (settling, accepting an offer);
* `undelegate`: the admin, the owner or an executor returns part of a
  delegation (withdraw, cancel, reject);
* `seize`: the admin debits any balance (Amulet: expiring dust; the DA
  registry: `Holding_ForceTransfer`).
-/

namespace Ownership

open Daml

/-- A settlement: its executors and its id. An owner delegates to the
executors of a settlement, in the context of that settlement.
Daml: splice/token-standard/splice-api-token-allocation-v2/daml/Splice/Api/Token/AllocationV2.daml:L38-L51 -/
structure Settlement where
  /-- The parties who may settle it. -/
  executors : List Party
  /-- Its identifier. -/
  id : String
  deriving DecidableEq

/-- The abstract state: balances, and delegations.
Model: the ownership model of the sidequest (JOURNAL.md, 2026-11-10) -/
structure State where
  /-- The total amount of each party's holdings, locked or not. -/
  balance : Party → Decimal
  /-- What each owner delegated to the executors of each settlement, not yet
  spent or returned. -/
  delegated : Settlement × Party → Decimal

/-- The initial state: no holdings, no delegations.
Model: the ownership model of the sidequest -/
def State.init : State := ⟨fun _ => 0, fun _ => 0⟩

/-- Add `a` to the entry for `k`.
Model: the ownership model of the sidequest -/
def credit {α : Type} [DecidableEq α] (f : α → Decimal) (k : α) (a : Decimal) : α → Decimal :=
  fun k' => if k' = k then f k' + a else f k'

/-- One step of the model for the instrument administered by `admin`: from
the first state to the last, taken by the party in the middle.
Model: the ownership model of the sidequest -/
inductive Step (admin : Party) : State → Party → State → Prop
  /-- Anybody credits `a` to party `q`. -/
  | credit (s : State) (p q : Party) (a : Decimal) (ha : 0 ≤ a) :
      Step admin s p { s with balance := credit s.balance q a }
  /-- Party `p` debits `a` from its own balance; e.g., for a burn or to transfer to another party.

  Question: how would the refinement proof look for an amulet transfer that mints some coupons, transfers to multiple parties, and returns change to the owner?

  -/
  | debit (s : State) (p : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.balance p) :
      Step admin s p { s with balance := credit s.balance p (-a) }
  /-- Owner `o` allocates funds `a` to the executors of settlement `i`. -/
  | allocate (s : State) (o : Party) (i : Settlement) (a : Decimal) (ha : 0 ≤ a) :
      Step admin s o { s with delegated := credit s.delegated (i, o) a }
  /-- An executor of `i` debits `a` from owner `o`, within what `o`
  delegated to `i`. -/
  | settleAllocation (s : State) (p o : Party) (i : Settlement) (hp : p ∈ i.executors)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.delegated (i, o)) (hbal : a ≤ s.balance o) :
      Step admin s p { balance := credit s.balance o (-a),
                       delegated := credit s.delegated (i, o) (-a) }
  /-- The admin, the owner or an executor returns `a` of what `o` delegated
  to `i`. -/
  | cancelAllocation (s : State) (p o : Party) (i : Settlement)
      (hp : p = admin ∨ p = o ∨ p ∈ i.executors)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.delegated (i, o)) :
      Step admin s p { s with delegated := credit s.delegated (i, o) (-a) }
  /-- The admin debits `a` from party `q`'s balance.

  Add qualification that whether seizure is allowed/used is visible in the refinement thoerem.

  -/
  | seize (s : State) (q : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.balance q) :
      Step admin s admin { s with balance := credit s.balance q (-a) }

/-- The states reachable from `State.init` by steps of any parties.
Model: the ownership model of the sidequest -/
inductive Reachable (admin : Party) : State → Prop
  | init : Reachable admin State.init
  | step {s s' : State} {p : Party} : Reachable admin s → Step admin s p s' → Reachable admin s'

/-- Not vacuous: alice holds 5 and delegates 3 to carol's settlement; carol
spends them and credits bob. -/
example : ∃ s, Reachable "reg" s ∧
    s.balance "alice" = 2 ∧ s.balance "bob" = 3 ∧ s.delegated (⟨["carol"], "trade"⟩, "alice") = 0 := by
  have h1 := Reachable.step Reachable.init
    (Step.credit (admin := "reg") State.init "reg" "alice" 5 (by grind))
  have h2 := Reachable.step h1 (Step.delegate _ "alice" ⟨["carol"], "trade"⟩ 3 (by grind))
  have h3 := Reachable.step h2 (Step.spend _ "carol" "alice" ⟨["carol"], "trade"⟩ (by simp) 3
    (by grind) (by simp [credit, State.init]; grind) (by simp [credit, State.init]; grind))
  have h4 := Reachable.step h3 (Step.credit _ "carol" "bob" 3 (by grind))
  refine ⟨_, h4, ?_, ?_, ?_⟩ <;> simp [credit, State.init] <;> grind

end Ownership
