import SpliceLean.Stage2.Lawful

/-!
# Stage 2: transfers refine an escrow spec with locks (PROPOSAL, awaiting review)

The Stage 1 escrow spec (`SpliceLean/Stage1/Escrow.lean`), adapted to
TestTokenV2. Prose, the comparison with Stage 1, and the design choices:
`docs/stage2-escrow.md`.

**What is new.** In V2 the offered amount is not in the offer: it is a
separate token, locked until the transfer's deadline. Once the lock has
expired the token is the sender's again, with no step at all. So the abstract
state keeps **locks** as entries of their own, with their expiry, and time
enters the steps as a precondition ("at the ledger time `now`, this lock has
expired"). The abstraction itself does not depend on time, so abstract runs
chain across commits whatever their ledger times (DEVIATIONS.md, D2).

**The abstract state.**
* `free p i`: `p`'s unlocked amount of `i`.
* `locked c`: the locked token `c`: owner, instrument, amount, expiry.
* `pending c`: the transfer instruction `c`, as it is: its transfer (whose
  inputs are the locks it will settle) and its minted amount.
* `nextId`: the fresh-id counter.

**The steps** (each by one party, at a ledger time `now`): `instruct`,
`consolidate` (a transfer to oneself), `accept`, `cancel` (reject or
withdraw before the deadline), `expireCancel` (after it), `offerMint`, the
admin's own creates and archives, and `stutter`.

**The property: `refines`.** Every commit on a reachable ledger is one step,
taken by the commit's requester at the commit's ledger time.
-/

namespace Stage2

open Daml Ledger

namespace Escrow

/-- A locked token: owner, instrument, amount, and when the lock expires
(`none`: never).
Model: the escrow spec of Stage 2 (docs/stage2-escrow.md) -/
structure LockEntry where
  owner : Party
  instrumentId : InstrumentId
  amount : Decimal
  expiresAt : Option Time
  deriving DecidableEq, Repr

/-- Whether the lock has expired at `now` (expiry is inclusive, as in
`assertDeadlineExceeded`).
Model: the escrow spec of Stage 2 -/
def LockEntry.expired (l : LockEntry) (now : Time) : Bool :=
  match l.expiresAt with
  | some t => decide (t ≤ now)
  | none => false

/-- The abstract state: free amounts, locks, pending instructions, and the
fresh-id counter.
Model: the escrow spec of Stage 2 -/
structure State where
  free : Party → InstrumentId → Decimal
  locked : ContractId → Option LockEntry
  pending : ContractId → Option TokenTransferOffer
  nextId : ContractId

/-- Add `a` to `p`'s free amount of `i`.
Model: the escrow spec of Stage 2 -/
def credit (f : Party → InstrumentId → Decimal) (p : Party) (i : InstrumentId) (a : Decimal) :
    Party → InstrumentId → Decimal :=
  fun q j => if q = p ∧ j = i then f q j + a else f q j

/-- Set the entry under `c`.
Model: the escrow spec of Stage 2 -/
def put {α : Type} (m : ContractId → Option α) (c : ContractId) (v : α) : ContractId → Option α :=
  fun c' => if c' = c then some v else m c'

/-- Remove the entries under the ids `cs`.
Model: the escrow spec of Stage 2 -/
def dropAll {α : Type} (m : ContractId → Option α) (cs : List ContractId) : ContractId → Option α :=
  fun c' => if c' ∈ cs then none else m c'

/-- The total amount of the locks `cs`.
Model: the escrow spec of Stage 2 -/
def lockSum (A : State) (cs : List ContractId) : Decimal :=
  (cs.map fun c => match A.locked c with
    | some l => l.amount
    | none => 0).sum

/-- The locks `cs` are distinct, present, owned by `p` (if `p` is a party),
and of instrument `i`.
Model: the escrow spec of Stage 2 -/
def LocksOf (A : State) (owner : Option Party) (i : InstrumentId) (cs : List ContractId) : Prop :=
  cs.Nodup ∧ ∀ c ∈ cs, ∃ l, A.locked c = some l ∧ some l.owner = owner ∧ l.instrumentId = i

/-- One step of the escrow system, taken by a party at a ledger time. Every
step may advance the fresh-id counter (to `n`); new entries get ids in
`[A.nextId, n)`.
Model: the escrow spec of Stage 2 (docs/stage2-escrow.md) -/
inductive Step : State → Party → Time → State → Prop
  /-- Nothing changes. -/
  | stutter (A : State) (p : Party) (now : Time) (n : ContractId) (hn : A.nextId ≤ n) :
      Step A p now { A with nextId := n }
  /-- The sender instructs a transfer to someone else, before its deadline.
  It pays with free amounts and with its own locks that have expired (`E`);
  the amount is locked in a new lock `L` until the deadline, and the
  instruction `c` is pending, with `L` as its input. -/
  | instruct (A : State) (p : Party) (now : Time) (t : Transfer) (E : List ContractId)
      (L c n : ContractId)
      (hs : t.sender = basicAccount p) (hr : t.receiver ≠ t.sender)
      (htime : t.requestedAt ≤ now ∧ now < t.executeBefore) (hpos : 0 < t.amount)
      (hE : LocksOf A (some p) t.instrumentId E) (hexp : ∀ c ∈ E, ∃ l, A.locked c = some l ∧ l.expired now)
      (hfunds : t.amount ≤ A.free p t.instrumentId + lockSum A E)
      (hfresh : A.nextId ≤ L ∧ L < c ∧ c < n) :
      Step A p now
        { free := credit A.free p t.instrumentId (lockSum A E - t.amount)
          locked := put (dropAll A.locked E) L
            ⟨p, t.instrumentId, t.amount, some t.executeBefore⟩
          pending := put A.pending c { transfer := { t with inputHoldingCids := [L] }, mintAmount := 0 }
          nextId := n }
  /-- A transfer to oneself: the expired locks `E` become free. -/
  | consolidate (A : State) (p : Party) (now : Time) (i : InstrumentId) (E : List ContractId)
      (amount : Decimal) (n : ContractId)
      (hE : LocksOf A (some p) i E) (hexp : ∀ c ∈ E, ∃ l, A.locked c = some l ∧ l.expired now)
      (hpos : 0 < amount) (hfunds : amount ≤ A.free p i + lockSum A E) (hn : A.nextId ≤ n) :
      Step A p now
        { free := credit A.free p i (lockSum A E)
          locked := dropAll A.locked E
          pending := A.pending
          nextId := n }
  /-- The receiver accepts, before the deadline: the input locks go, the
  receiver is credited the amount, and any excess of the locks over the
  amount returns to the sender. -/
  | accept (A : State) (r : Party) (now : Time) (c : ContractId) (o : TokenTransferOffer)
      (n : ContractId)
      (hp : A.pending c = some o) (hr : o.transfer.receiver = basicAccount r)
      (htime : now < o.transfer.executeBefore)
      (hL : LocksOf A o.transfer.sender.owner o.transfer.instrumentId o.transfer.inputHoldingCids)
      (hfunds : o.transfer.amount ≤ lockSum A o.transfer.inputHoldingCids + o.mintAmount)
      (hn : A.nextId ≤ n) :
      Step A r now
        { free := credit (credit A.free r o.transfer.instrumentId o.transfer.amount)
            (accountPrincipal o.transfer.instrumentId.admin o.transfer.sender) o.transfer.instrumentId
            (max 0 (lockSum A o.transfer.inputHoldingCids - o.transfer.amount))
          locked := dropAll A.locked o.transfer.inputHoldingCids
          pending := dropAll A.pending [c]
          nextId := n }
  /-- The receiver rejects, or the sender withdraws, before the deadline: the
  input locks go, and the sender is credited the amount (nothing for the mint
  account). -/
  | cancel (A : State) (p : Party) (now : Time) (c : ContractId) (o : TokenTransferOffer)
      (n : ContractId)
      (hp : A.pending c = some o)
      (hwho : p = accountOwnerForV1 o.transfer.receiver ∨ p = accountOwnerForV1 o.transfer.sender)
      (htime : now < o.transfer.executeBefore)
      (hL : LocksOf A o.transfer.sender.owner o.transfer.instrumentId o.transfer.inputHoldingCids)
      (hn : A.nextId ≤ n) :
      Step A p now
        { free := match o.transfer.sender.owner with
            | some s => credit A.free s o.transfer.instrumentId o.transfer.amount
            | none => A.free
          locked := dropAll A.locked o.transfer.inputHoldingCids
          pending := dropAll A.pending [c]
          nextId := n }
  /-- The receiver rejects, or the sender withdraws, after the deadline: the
  instruction goes, and its locks stay (they have expired, so they are the
  sender's to spend). -/
  | expireCancel (A : State) (p : Party) (now : Time) (c : ContractId) (o : TokenTransferOffer)
      (n : ContractId)
      (hp : A.pending c = some o)
      (hwho : p = accountOwnerForV1 o.transfer.receiver ∨ p = accountOwnerForV1 o.transfer.sender)
      (htime : o.transfer.executeBefore ≤ now) (hn : A.nextId ≤ n) :
      Step A p now { A with pending := dropAll A.pending [c], nextId := n }
  /-- The admin offers new tokens of its instrument from the mint account. -/
  | offerMint (A : State) (now : Time) (c : ContractId) (receiver : Account) (amount : Decimal)
      (i : InstrumentId) (offeredAt : Time) (n : ContractId)
      (htime : offeredAt ≤ now) (hpos : 0 < amount) (hfresh : A.nextId ≤ c ∧ c < n) :
      Step A i.admin now
        { A with
          pending := put A.pending c
            { transfer := { sender := mintAccount, receiver, amount, instrumentId := i,
                            inputHoldingCids := [], requestedAt := offeredAt,
                            executeBefore := offeredAt + sevenDays },
              mintAmount := amount }
          nextId := n }
  /-- The admin creates or archives a holding of its own: an unlocked amount. -/
  | adminFree (A : State) (now : Time) (i : InstrumentId) (a : Decimal) (n : ContractId)
      (hfunds : 0 ≤ A.free i.admin i + a) (hn : A.nextId ≤ n) :
      Step A i.admin now { A with free := credit A.free i.admin i a, nextId := n }
  /-- The admin creates a locked holding of its own. -/
  | adminLock (A : State) (now : Time) (c : ContractId) (l : LockEntry) (n : ContractId)
      (hown : l.owner = l.instrumentId.admin) (hpos : 0 < l.amount)
      (hfresh : A.nextId ≤ c ∧ c < n) :
      Step A l.owner now { A with locked := put A.locked c l, nextId := n }
  /-- The admin archives a locked holding of its own. -/
  | adminUnlock (A : State) (now : Time) (c : ContractId) (l : LockEntry) (n : ContractId)
      (hl : A.locked c = some l) (hown : l.owner = l.instrumentId.admin) (hn : A.nextId ≤ n) :
      Step A l.owner now { A with locked := dropAll A.locked [c], nextId := n }
  /-- The admin creates an instruction from its own account or the mint
  account, directly. -/
  | adminOffer (A : State) (now : Time) (c : ContractId) (o : TokenTransferOffer) (n : ContractId)
      (hown : accountPrincipal o.transfer.instrumentId.admin o.transfer.sender =
        o.transfer.instrumentId.admin)
      (hvalid : isValidTransfer o.transfer = true) (hfresh : A.nextId ≤ c ∧ c < n) :
      Step A o.transfer.instrumentId.admin now { A with pending := put A.pending c o, nextId := n }
  /-- The admin archives such an instruction. -/
  | adminUnoffer (A : State) (now : Time) (c : ContractId) (o : TokenTransferOffer) (n : ContractId)
      (hp : A.pending c = some o)
      (hown : accountPrincipal o.transfer.instrumentId.admin o.transfer.sender =
        o.transfer.instrumentId.admin)
      (hn : A.nextId ≤ n) :
      Step A o.transfer.instrumentId.admin now { A with pending := dropAll A.pending [c], nextId := n }

/-- The initial state.
Model: the escrow spec of Stage 2 -/
def State.init : State := ⟨fun _ _ => 0, fun _ => none, fun _ => none, 0⟩

end Escrow

/-- A contract's unlocked amount of `i` for `p`: an unlocked token's.
Model: the abstraction function of the Stage 2 escrow spec -/
def freeOf (p : Party) (i : InstrumentId) : TestToken → Decimal
  | .token tok =>
    if tok.holding.account.owner = some p ∧ tok.holding.instrumentId = i ∧ tok.holding.lock = none
    then tok.holding.amount else 0
  | _ => 0

/-- A locked token, as a lock entry.
Model: the abstraction function of the Stage 2 escrow spec -/
def lockOf? : TestToken → Option Escrow.LockEntry
  | .token tok =>
    match tok.holding.account.owner, tok.holding.lock with
    | some p, some l => some ⟨p, tok.holding.instrumentId, tok.holding.amount, l.expiresAt⟩
    | _, _ => none
  | _ => none

/-- An instruction, as it is.
Model: the abstraction function of the Stage 2 escrow spec -/
def offerOf? : TestToken → Option TokenTransferOffer
  | .tokenTransferOffer o => some o
  | _ => none

/-- The escrow state a ledger state stands for: unlocked tokens are free,
locked tokens are locks, instructions are pending, by contract id.
Model: the abstraction function of the Stage 2 escrow spec (docs/stage2-escrow.md) -/
def abstraction (s : State) : Escrow.State where
  free p i := s.sumBy (freeOf p i)
  locked c := (s.lookup c).bind lockOf?
  pending c := (s.lookup c).bind offerOf?
  nextId := s.nextId

/-- **Transfers refine the escrow spec with locks (Stage 2, PROPOSED).**
Every commit on a reachable ledger is one step of the escrow system, taken
by the commit's requester at the commit's ledger time. -/
theorem refines {s s' : State} {c : Commit TestToken Choice} {tx : Action}
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    Escrow.Step (abstraction s) c.requester c.now (abstraction s') := by
  sorry -- pending property

end Stage2
