import SpliceLean.Daml.Prelude

/-!
# Sidequest: an abstract model of supply (PROPOSAL, awaiting review)

The model that token registries should refine, for the **total-supply lens**
(JOURNAL.md, 2026-11-10, "Sidequest"). One model per instrument: its admin is
a parameter.

**State.** Two maps from parties to amounts:
* `balance p`: what `p` holds;
* `mintable p`: what `p` has been approved to mint and has not minted yet.

**Steps**, each taken by one party (the actor):
* `mint`: the admin mints directly into its own balance;
* `approve`: the admin approves mints, any number, for any parties, in one
  step (Amulet: an `IssuingMiningRound`, or a batch of `RewardCouponV2`s);
* `claim`: a party mints part of its mintable amount into its balance.

Amounts are non-negative; nothing else is checked. Supply (the sum of all
balances) therefore grows only by `mint`, which only the admin takes, or by
`claim`, which never exceeds what the admin approved for that party.
-/

namespace Sidequest.Supply

open Daml

/-- The abstract state: balances and approved, not yet minted amounts.
Model: the supply model of the sidequest (JOURNAL.md, 2026-11-10) -/
structure State where
  balance : Party → Decimal
  mintable : Party → Decimal

/-- The initial state: nothing held, nothing approved.
Model: the supply model of the sidequest -/
def State.init : State := ⟨fun _ => 0, fun _ => 0⟩

/-- Add `a` to `p`'s entry.
Model: the supply model of the sidequest -/
def credit (f : Party → Decimal) (p : Party) (a : Decimal) : Party → Decimal :=
  fun q => if q = p then f q + a else f q

/-- Add each approval `(p, a)` to `p`'s entry.
Model: the supply model of the sidequest -/
def creditAll (f : Party → Decimal) : List (Party × Decimal) → Party → Decimal
  | [] => f
  | (p, a) :: gs => creditAll (credit f p a) gs

/-- One step of the model for the instrument administered by `admin`: from
the first state to the last, taken by the party in the middle.
Model: the supply model of the sidequest -/
inductive Step (admin : Party) : State → Party → State → Prop
  /-- The admin mints `a` into its own balance. -/
  | mint (s : State) (a : Decimal) (ha : 0 ≤ a) :
      Step admin s admin { s with balance := credit s.balance admin a }
  /-- The admin approves the mints `gs`: amount `a` for party `p`, for each
  `(p, a)`. -/
  | approve (s : State) (gs : List (Party × Decimal)) (ha : ∀ g ∈ gs, 0 ≤ g.2) :
      Step admin s admin { s with mintable := creditAll s.mintable gs }
  /-- Party `p` mints `a` of its mintable amount. -/
  | claim (s : State) (p : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.mintable p) :
      Step admin s p
        { balance := credit s.balance p a, mintable := credit s.mintable p (-a) }

/-- The states reachable from `State.init` by steps of any parties.
Model: the supply model of the sidequest -/
inductive Reachable (admin : Party) : State → Prop
  | init : Reachable admin State.init
  | step {s s' : State} {p : Party} : Reachable admin s → Step admin s p s' → Reachable admin s'

/-- Not vacuous: the admin approves 5 for alice, who mints 3 of it. -/
example : ∃ s, Reachable "dso" s ∧ s.balance "alice" = 3 ∧ s.mintable "alice" = 2 := by
  have h1 := Reachable.step Reachable.init
    (Step.approve (admin := "dso") State.init [("alice", 5)] (by simp; grind))
  have h2 := Reachable.step h1 (Step.claim _ "alice" 3 (by grind)
    (by simp [creditAll, credit, State.init]; grind))
  refine ⟨_, h2, ?_, ?_⟩ <;> simp [credit, creditAll, State.init] <;> grind

end Sidequest.Supply
