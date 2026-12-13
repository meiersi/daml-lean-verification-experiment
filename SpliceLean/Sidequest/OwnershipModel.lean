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
  registry: `Holding_ForceTransfer`), only in models with `seizure`.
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
the first state to the last, taken by the party in the middle. `seizure`
says whether the admin may seize holdings, so that each refinement theorem
shows whether its registry needs it.

Undo the seizure aspect: better pushed into a lower-level model or handled separately in the refinement.

Model: the ownership model of the sidequest -/
inductive Step (admin : Party) (seizure : Bool) : State → Party → State → Prop
  /-- Anybody credits `a` to party `q`; e.g., receiving a transfer, claiming rewards, a mint.

  Use this more brief style where sensible.

  -/
  | credit (s : State) (p q : Party) (a : Decimal) (ha : 0 ≤ a) :
      Step admin seizure s p { s with balance := credit s.balance q a }
  /-- Party `p` debits `a` from its own balance.
  For example: a burn, or, followed by `credit`s, a transfer. An Amulet
  transfer by `p` with reward coupons `c` and outputs `oₖ` to receivers `rₖ`
  is `credit p c`, `debit p (Σ oₖ)`, then `credit rₖ oₖ` for each `k`: the
  archived inputs and the change are `p`'s on both sides, so they cancel. -/
  | debit (s : State) (p : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.balance p) :
      Step admin seizure s p { s with balance := credit s.balance p (-a) }
  /-- Owner `o` delegates control over `a` to the executors of settlement `i`.
  For example: an allocation for `i`, or a transfer offer, which delegates
  to its receiver as the only executor. The owner may still spend the
  amount itself; then the delegation cannot be used. -/
  | delegate (s : State) (o : Party) (i : Settlement) (a : Decimal) (ha : 0 ≤ a) :
      Step admin seizure s o { s with delegated := credit s.delegated (i, o) a }
  /-- An executor of `i` debits `a` from owner `o`, within what `o`
  delegated to `i`.
  For example: settling a batch (followed by `credit`s to the receivers),
  or accepting an offer (followed by a `credit` to the receiver).

  We do need multiple parties acting, as the executors must act jointly.
  -/
  | spend (s : State) (p o : Party) (i : Settlement) (hp : p ∈ i.executors)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.delegated (i, o)) (hbal : a ≤ s.balance o) :
      Step admin seizure s p { balance := credit s.balance o (-a),
                               delegated := credit s.delegated (i, o) (-a) }
  /-- The admin, the owner or an executor returns `a` of what `o` delegated
  to `i`.
  For example: withdrawing or cancelling an allocation; withdrawing or
  rejecting an offer; the admin expiring either. -/
  | undelegate (s : State) (p o : Party) (i : Settlement)
      (hp : p = admin ∨ p = o ∨ p ∈ i.executors)
      (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.delegated (i, o)) :
      Step admin seizure s p { s with delegated := credit s.delegated (i, o) (-a) }
  /-- The admin debits `a` from party `q`'s balance, if the model allows
  seizure.
  For example: Amulet's DSO expiring dust; the DA registry's
  `Holding_ForceTransfer` (followed by a `credit` to the registrar). -/
  | seize (s : State) (hs : seizure = true) (q : Party) (a : Decimal) (ha : 0 ≤ a)
      (hle : a ≤ s.balance q) :
      Step admin seizure s admin { s with balance := credit s.balance q (-a) }

/-- The states reachable from `State.init` by steps of any parties.
Model: the ownership model of the sidequest -/
inductive Reachable (admin : Party) (seizure : Bool) : State → Prop
  | init : Reachable admin seizure State.init
  | step {s s' : State} {p : Party} :
      Reachable admin seizure s → Step admin seizure s p s' → Reachable admin seizure s'

/-- Not vacuous, without seizure: alice holds 5 and delegates 3 to carol's
settlement; carol spends them and credits bob. -/
example : ∃ s, Reachable "reg" false s ∧
    s.balance "alice" = 2 ∧ s.balance "bob" = 3 ∧ s.delegated (⟨["carol"], "trade"⟩, "alice") = 0 := by
  have h1 := Reachable.step Reachable.init
    (Step.credit (admin := "reg") (seizure := false) State.init "reg" "alice" 5 (by grind))
  have h2 := Reachable.step h1 (Step.delegate _ "alice" ⟨["carol"], "trade"⟩ 3 (by grind))
  have h3 := Reachable.step h2 (Step.spend _ "carol" "alice" ⟨["carol"], "trade"⟩ (by simp) 3
    (by grind) (by simp [credit, State.init]; grind) (by simp [credit, State.init]; grind))
  have h4 := Reachable.step h3 (Step.credit _ "carol" "bob" 3 (by grind))
  refine ⟨_, h4, ?_, ?_, ?_⟩ <;> simp [credit, State.init] <;> grind

end Ownership
