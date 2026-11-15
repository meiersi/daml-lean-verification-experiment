import SpliceLean.Stage1.Holdings

/-!
# Stage 1: transfers refine an escrow spec (PROPOSAL, awaiting review)

A high-level characterisation of "transfers work as expected": the token
code, seen through an abstraction function, behaves like a small escrow
system that can be read without the Daml. Prose and rationale:
`docs/stage1-escrow.md`.

**The abstract system** (`Escrow.State`, `Escrow.Step`). Each party has a
*free* balance per instrument, and there is a set of *pending* transfers,
keyed by id. A step is taken by one party:

* `instruct`: the sender moves `amount` from its free balance into a new
  pending transfer to someone else;
* `accept`: the receiver takes a pending transfer; it is credited to the
  receiver's free balance;
* `reject` (the receiver) and `withdraw` (the sender): the pending transfer
  goes back to the sender's free balance;
* `mint` and `burn`: the instrument admin creates or destroys free amounts of
  its own; `mintOffer` and `burnOffer`: the same, directly as a pending
  transfer from the admin;
* `stutter`: nothing changes.

Pending ids are fresh: a new pending transfer gets an id that was never
used, so a settled transfer can never come back.

**The property: `refines`.** Every commit on a reachable ledger is one step
of the escrow system, taken by the commit's requester, between the
abstractions of the states before and after.
-/

namespace Stage1

open Daml Ledger

namespace Escrow

/-- The abstract state: free balances, pending transfers by id, and the next
fresh id.
Model: the escrow spec of transfers (docs/stage1-escrow.md) -/
structure State where
  free : Party → InstrumentId → Decimal
  pending : ContractId → Option Transfer
  nextId : ContractId

/-- The initial state: no balances, nothing pending.
Model: the escrow spec of transfers -/
def State.init : State := ⟨fun _ _ => 0, fun _ => none, 0⟩

/-- Add `a` to `p`'s free balance of `i`.
Model: the escrow spec of transfers -/
def credit (f : Party → InstrumentId → Decimal) (p : Party) (i : InstrumentId) (a : Decimal) :
    Party → InstrumentId → Decimal :=
  fun q j => if q = p ∧ j = i then f q j + a else f q j

/-- Make `t` pending under `cid`.
Model: the escrow spec of transfers -/
def put (m : ContractId → Option Transfer) (cid : ContractId) (t : Transfer) :
    ContractId → Option Transfer :=
  fun c => if c = cid then some t else m c

/-- Settle the pending transfer `cid`.
Model: the escrow spec of transfers -/
def drop (m : ContractId → Option Transfer) (cid : ContractId) : ContractId → Option Transfer :=
  fun c => if c = cid then none else m c

/-- One step of the escrow system, taken by the given party. Every step may
advance the fresh-id counter (to `n`); a new pending transfer gets an id in
`[A.nextId, n)`.
Model: the escrow spec of transfers (docs/stage1-escrow.md) -/
inductive Step : State → Party → State → Prop
  /-- Nothing changes (e.g. a fetch, or a transfer to oneself). -/
  | stutter (A : State) (p : Party) (n : ContractId) (hn : A.nextId ≤ n) :
      Step A p { A with nextId := n }
  /-- The sender puts `t.amount` of its free balance into a new pending transfer. -/
  | instruct (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hfresh : A.nextId ≤ cid) (hn : cid < n)
      (hother : t.sender ≠ t.receiver) (hpos : 0 < t.amount)
      (hfunds : t.amount ≤ A.free t.sender t.instrumentId) :
      Step A t.sender
        { free := credit A.free t.sender t.instrumentId (-t.amount)
          pending := put A.pending cid t
          nextId := n }
  /-- The receiver accepts: the amount becomes the receiver's. -/
  | accept (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hp : A.pending cid = some t) (hn : A.nextId ≤ n) :
      Step A t.receiver
        { free := credit A.free t.receiver t.instrumentId t.amount
          pending := drop A.pending cid
          nextId := n }
  /-- The receiver rejects: the amount goes back to the sender. -/
  | reject (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hp : A.pending cid = some t) (hn : A.nextId ≤ n) :
      Step A t.receiver
        { free := credit A.free t.sender t.instrumentId t.amount
          pending := drop A.pending cid
          nextId := n }
  /-- The sender withdraws: the amount goes back to the sender. -/
  | withdraw (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hp : A.pending cid = some t) (hn : A.nextId ≤ n) :
      Step A t.sender
        { free := credit A.free t.sender t.instrumentId t.amount
          pending := drop A.pending cid
          nextId := n }
  /-- The admin creates a free amount of its own instrument, for itself. -/
  | mint (A : State) (i : InstrumentId) (a : Decimal) (n : ContractId)
      (hpos : 0 < a) (hn : A.nextId ≤ n) :
      Step A i.admin { A with free := credit A.free i.admin i a, nextId := n }
  /-- The admin destroys a free amount of its own. -/
  | burn (A : State) (i : InstrumentId) (a : Decimal) (n : ContractId)
      (hpos : 0 < a) (hfunds : a ≤ A.free i.admin i) (hn : A.nextId ≤ n) :
      Step A i.admin { A with free := credit A.free i.admin i (-a), nextId := n }
  /-- The admin creates a pending transfer from itself, from new amounts. -/
  | mintOffer (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hadmin : t.sender = t.instrumentId.admin)
      (hfresh : A.nextId ≤ cid) (hn : cid < n) (hpos : 0 < t.amount) :
      Step A t.sender { A with pending := put A.pending cid t, nextId := n }
  /-- The admin destroys a pending transfer from itself. -/
  | burnOffer (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hadmin : t.sender = t.instrumentId.admin)
      (hp : A.pending cid = some t) (hn : A.nextId ≤ n) :
      Step A t.sender { A with pending := drop A.pending cid, nextId := n }

end Escrow

/-- The free amount of `i` that contract `t` holds for `p`: a `Token`'s amount
if `p` owns it and it is of `i`. (Every `Token` is unlocked, by `ensure`.)
Model: the abstraction function of the escrow spec -/
def freeOf (p : Party) (i : InstrumentId) : TestToken → Decimal
  | .token tok => if tok.holding.owner = p ∧ tok.holding.instrumentId = i then tok.holding.amount else 0
  | _ => 0

/-- The escrow state a ledger state stands for: free balances are the
`Token`s, pending transfers are the `TokenTransferOffer`s by contract id, and
the fresh-id counter is the ledger's.
Model: the abstraction function of the escrow spec (docs/stage1-escrow.md) -/
def abstraction (s : State) : Escrow.State where
  free p i := (s.active.map fun (_, t) => freeOf p i t).sum
  pending cid :=
    match s.lookup cid with
    | some (.tokenTransferOffer o) => some o.transfer
    | _ => none
  nextId := s.nextId

theorem abstraction_empty : abstraction State.empty = Escrow.State.init := by
  simp [abstraction, Escrow.State.init, Ledger.State.empty, Ledger.State.lookup]

/-- **Transfers refine the escrow spec (Stage 1, PROPOSED).** Every commit on
a reachable ledger is one step of the escrow system, taken by the commit's
requester. -/
theorem refines {s s' : State} {c : Commit TestToken Choice} {tx : Action}
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    Escrow.Step (abstraction s) c.requester (abstraction s') := by
  sorry -- pending property

end Stage1
