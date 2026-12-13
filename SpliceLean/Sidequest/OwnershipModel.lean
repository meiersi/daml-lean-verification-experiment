import SpliceLean.Daml.Prelude

/-!
# Sidequest: an abstract model of ownership (PROPOSAL, awaiting review)

The model that token registries should refine for the **ownership lens**
(JOURNAL.md, sidequest entry from 2026-11-10: "owner controls outflows").
What it is meant to make obvious: **a party's balance falls only by its own
steps, by moves to receivers it named, or by the admin.** It is the
supply model's sibling (`SupplyModel.lean`): one model per instrument, the
admin is a parameter, and each step is taken by one party.

**State.**
* `balance p`: the total amount of `p`'s holdings, locked or not;
* `allowance o r`: what owner `o` agreed may be moved from its balance to
  `r`, not yet moved or dropped.

**Steps:**
* `credit`: anybody credits any party. Inflows are the supply lens's
  concern, so this lens leaves them free;
* `debit`: a party debits its own balance (with `credit`, a transfer; on its
  own, a burn);
* `grant`: an owner allows an amount to be moved from it to a receiver
  (a transfer offer, an allocation);
* `drop`: anybody drops part of an allowance (withdraw, reject, cancel,
  expire);
* `settle`: anybody moves amounts from owners to receivers, each within the
  owner's allowance for that receiver, as one step (accepting an offer,
  settling a batch);
* `seize`: the admin debits any balance (Amulet: expiring dust; the DA
  registry: `Holding_ForceTransfer`).

So in a step by `q`, a balance `p ≠ q` falls only by `settle`, which lowers
`p`'s allowances by the same amount and credits the receivers `p` named, or
by `seize`, if `q` is the admin. Locks restrict owners, not outflows, so the
model leaves them out: an owner may spend what it granted, and a `settle`
needs the balance. Who triggers a `settle` is free: an allowance fixes the
owner, the receiver and the amount, not the executor.
-/

namespace Ownership

open Daml

/-- The abstract state: balances, and allowances from owners to receivers.
Model: the ownership model of the sidequest (JOURNAL.md, 2026-11-10) -/
structure State where
  /-- The total amount of each party's holdings, locked or not. -/
  balance : Party → Decimal
  /-- What each owner agreed may be moved from it to each receiver, not yet
  moved or dropped. -/
  allowance : Party → Party → Decimal

/-- The initial state: no holdings, no allowances.
Model: the ownership model of the sidequest -/
def State.init : State := ⟨fun _ => 0, fun _ _ => 0⟩

/-- Add `a` to `p`'s entry.
Model: the ownership model of the sidequest -/
def credit (f : Party → Decimal) (p : Party) (a : Decimal) : Party → Decimal :=
  fun q => if q = p then f q + a else f q

/-- Add `a` to the entry of owner `o` and receiver `r`.
Model: the ownership model of the sidequest -/
def credit2 (f : Party → Party → Decimal) (o r : Party) (a : Decimal) :
    Party → Party → Decimal :=
  fun o' r' => if o' = o ∧ r' = r then f o' r' + a else f o' r'

/-- Move each leg `(o, r, a)`: `a` from `o`'s balance and from `o`'s
allowance for `r`, to `r`'s balance.
Model: the ownership model of the sidequest -/
def settleAll (s : State) : List (Party × Party × Decimal) → State
  | [] => s
  | (o, r, a) :: ls =>
    settleAll { balance := credit (credit s.balance o (-a)) r a,
                allowance := credit2 s.allowance o r (-a) } ls

/-- One step of the model for the instrument administered by `admin`: from
the first state to the last, taken by the party in the middle.
Model: the ownership model of the sidequest -/
inductive Step (admin : Party) : State → Party → State → Prop
  /-- Anybody credits `a` to party `q`. -/
  | credit (s : State) (p q : Party) (a : Decimal) (ha : 0 ≤ a) :
      Step admin s p { s with balance := credit s.balance q a }
  /-- Party `p` debits `a` from its own balance. -/
  | debit (s : State) (p : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.balance p) :
      Step admin s p { s with balance := credit s.balance p (-a) }
  /-- Owner `o` allows `a` to be moved from it to receiver `r`. -/
  | grant (s : State) (o r : Party) (a : Decimal) (ha : 0 ≤ a) :
      Step admin s o { s with allowance := credit2 s.allowance o r a }
  /-- Anybody drops `a` of what `o` allowed to move to `r`. -/
  | drop (s : State) (p o r : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.allowance o r) :
      Step admin s p { s with allowance := credit2 s.allowance o r (-a) }
  /-- Anybody moves the legs `ls`: amount `a` from owner `o` to receiver `r`,
  for each `(o, r, a)`, within allowances and balances after all legs. -/
  | settle (s : State) (p : Party) (ls : List (Party × Party × Decimal))
      (ha : ∀ l ∈ ls, 0 ≤ l.2.2)
      (hallow : ∀ o r, 0 ≤ (settleAll s ls).allowance o r)
      (hbal : ∀ q, 0 ≤ (settleAll s ls).balance q) :
      Step admin s p (settleAll s ls)
  /-- The admin debits `a` from party `q`'s balance. -/
  | seize (s : State) (q : Party) (a : Decimal) (ha : 0 ≤ a) (hle : a ≤ s.balance q) :
      Step admin s admin { s with balance := credit s.balance q (-a) }

/-- The states reachable from `State.init` by steps of any parties.
Model: the ownership model of the sidequest -/
inductive Reachable (admin : Party) : State → Prop
  | init : Reachable admin State.init
  | step {s s' : State} {p : Party} : Reachable admin s → Step admin s p s' → Reachable admin s'

/-- Not vacuous: alice gets 5 and allows bob 3, which carol (an executor)
moves to bob. -/
example : ∃ s, Reachable "dso" s ∧
    s.balance "alice" = 2 ∧ s.balance "bob" = 3 ∧ s.allowance "alice" "bob" = 0 := by
  have h1 := Reachable.step Reachable.init
    (Step.credit (admin := "dso") State.init "dso" "alice" 5 (by grind))
  have h2 := Reachable.step h1 (Step.grant _ "alice" "bob" 3 (by grind))
  have h3 := Reachable.step h2 (Step.settle _ "carol" [("alice", "bob", 3)]
    (by simp; grind)
    (by intro o r; simp [settleAll, credit2, State.init]; grind)
    (by intro q; simp [settleAll, credit, State.init]; grind))
  refine ⟨_, h3, ?_, ?_, ?_⟩ <;> simp [settleAll, credit, credit2, State.init] <;> grind

end Ownership
