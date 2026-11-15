import SpliceLean

/-!
# Statement and axiom pins

The maintainer reviews every property statement and every definition it
depends on. This file pins what was reviewed, so that any change to it shows
up as an explicit diff in a commit.

For each reviewed property `P`:

* `#check @P` and `#print` of each definition it depends on, under
  `#guard_msgs`: the statement pin;
* `#print axioms P` under `#guard_msgs`: the axiom pin. A proved property
  shows at most `[propext, Classical.choice, Quot.sound]`. A stated but not
  yet proved property also shows `sorryAx`.

Update a pin only together with the maintainer's agreement, recorded in
`JOURNAL.md`.

Pinned here: the statement and the Stage 1 definitions it names. The
ledger model it rests on (`Ledger.applyCommit`, `Ledger.Reachable` and what
they use) is reviewed through the commits that change `SpliceLean/Ledger.lean`.
-/


-- Stage 1: balance changes (agreed 2026-11-15)

/--
info: Stage1.balance_change : ∀ (q : Daml.Party) (i : Stage1.InstrumentId) {s s' : Stage1.State}
  {c : Ledger.Commit Stage1.TestToken Stage1.Choice} {tx : Stage1.Action},
  Ledger.Reachable Stage1.TestToken Stage1.Choice s →
    Ledger.applyCommit s c = Except.ok (s', tx) →
      Stage1.balance q i s' = Stage1.balance q i s + Stage1.balanceDelta s q i c.cmd
-/
#guard_msgs in
#check @Stage1.balance_change

/--
info: def Stage1.balanceDelta : Stage1.State → Daml.Party → Stage1.InstrumentId → Stage1.Cmd → Daml.Decimal :=
fun s q i x =>
  match x with
  | Ledger.Cmd.create t => Stage1.amountOf q i t
  | Ledger.Cmd.archive cid actors =>
    match Ledger.State.lookup s cid with
    | some t => -Stage1.amountOf q i t
    | none => 0
  | Ledger.Cmd.fetch cid actors => 0
  | Ledger.Cmd.exercise cid (Stage1.Choice.TransferFactory_PublicFetch expectedAdmin actor) actors => 0
  | Ledger.Cmd.exercise cid Stage1.Choice.TransferInstruction_Withdraw actors =>
    match Ledger.State.lookup s cid with
    | some (Stage1.TestToken.tokenTransferOffer o) =>
      Stage1.amountOf q i
          (Stage1.TestToken.token
            {
              holding :=
                have __src := Stage1.transferHoldingView o.transfer;
                { owner := __src.owner, instrumentId := __src.instrumentId, amount := __src.amount, lock := none } }) -
        Stage1.amountOf q i (Stage1.TestToken.tokenTransferOffer o)
    | x => 0
  | Ledger.Cmd.exercise cid Stage1.Choice.TransferInstruction_Reject actors =>
    match Ledger.State.lookup s cid with
    | some (Stage1.TestToken.tokenTransferOffer o) =>
      Stage1.amountOf q i
          (Stage1.TestToken.token
            {
              holding :=
                have __src := Stage1.transferHoldingView o.transfer;
                { owner := __src.owner, instrumentId := __src.instrumentId, amount := __src.amount, lock := none } }) -
        Stage1.amountOf q i (Stage1.TestToken.tokenTransferOffer o)
    | x => 0
  | Ledger.Cmd.exercise cid Stage1.Choice.TransferInstruction_Accept actors =>
    match Ledger.State.lookup s cid with
    | some (Stage1.TestToken.tokenTransferOffer o) =>
      Stage1.amountOf q i
          (Stage1.TestToken.token
            {
              holding :=
                have __src := Stage1.transferHoldingView o.transfer;
                { owner := o.transfer.receiver, instrumentId := __src.instrumentId, amount := __src.amount,
                  lock := none } }) -
        Stage1.amountOf q i (Stage1.TestToken.tokenTransferOffer o)
    | x => 0
  | Ledger.Cmd.exercise cid (Stage1.Choice.TransferInstruction_Update extraActors) actors => 0
  | Ledger.Cmd.exercise cid (Stage1.Choice.TransferFactory_Transfer expectedAdmin transfer) actors => 0
-/
#guard_msgs in
#print Stage1.balanceDelta

/--
info: def Stage1.balance : Daml.Party → Stage1.InstrumentId → Stage1.State → Daml.Decimal :=
fun q i s =>
  (List.map
      (fun x =>
        match x with
        | (fst, t) => Stage1.amountOf q i t)
      s.active).sum
-/
#guard_msgs in
#print Stage1.balance

/--
info: def Stage1.amountOf : Daml.Party → Stage1.InstrumentId → Stage1.TestToken → Daml.Decimal :=
fun q i t =>
  match Stage1.holdingView? t with
  | some h => if h.owner = q ∧ h.instrumentId = i then h.amount else 0
  | none => 0
-/
#guard_msgs in
#print Stage1.amountOf

/--
info: def Stage1.holdingView? : Stage1.TestToken → Option Stage1.HoldingView :=
fun x =>
  match x with
  | Stage1.TestToken.token t => some t.holding
  | Stage1.TestToken.tokenTransferOffer o => some (Stage1.transferHoldingView o.transfer)
  | Stage1.TestToken.tokenRules r => none
-/
#guard_msgs in
#print Stage1.holdingView?

/--
info: 'Stage1.balance_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Stage1.balance_change

-- Stage 1: ownership (agreed 2026-11-15), proved as a corollary of balance_change

/--
info: Stage1.ownership : ∀ (p : Daml.Party) (i : Stage1.InstrumentId) {s s' : Stage1.State}
  {c : Ledger.Commit Stage1.TestToken Stage1.Choice} {tx : Stage1.Action},
  Ledger.Reachable Stage1.TestToken Stage1.Choice s →
    Ledger.applyCommit s c = Except.ok (s', tx) →
      c.requester ≠ p →
        Stage1.balance p i s' = Stage1.balance p i s ∨
          ∃ cid actors o,
            c.cmd = Ledger.Cmd.exercise cid Stage1.Choice.TransferInstruction_Accept actors ∧
              Ledger.State.lookup s cid = some (Stage1.TestToken.tokenTransferOffer o) ∧
                o.transfer.sender = p ∧
                  o.transfer.receiver = c.requester ∧
                    o.transfer.instrumentId = i ∧ Stage1.balance p i s' = Stage1.balance p i s - o.transfer.amount
-/
#guard_msgs in
#check @Stage1.ownership

/--
info: 'Stage1.ownership' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Stage1.ownership
