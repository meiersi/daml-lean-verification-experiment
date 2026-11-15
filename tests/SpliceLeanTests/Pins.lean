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

Pinned here: each property's statement and the Stage 1 definitions it
names. The ledger model it rests on (`Ledger.applyCommit`, `Ledger.Reachable`
and what they use) is reviewed through the commits that change
`SpliceLean/Ledger.lean`. Lemmas are not pinned, however central: the axiom
pin of the property they serve covers them.
-/


-- Stage 1: ownership (agreed 2026-11-15). Proved from the key lemma
-- `Stage1.balance_change` (not pinned; see docs/stage1-ownership.md).

/--
info: Stage1.ownership : ∀ (p : Daml.Party) (i : Stage1.InstrumentId) {s s' : Stage1.State}
  {c : Ledger.Commit Stage1.TestToken Stage1.Choice} {tx : Stage1.Action},
  Ledger.Reachable Stage1.TestToken Stage1.Choice s →
    Ledger.applyCommit s c = Except.ok (s', tx) →
      c.requester ≠ p →
        Stage1.balance p i s' = Stage1.balance p i s ∨
          ∃ cid o,
            c.cmd = Ledger.Cmd.exercise cid Stage1.Choice.TransferInstruction_Accept ∧
              Ledger.State.lookup s cid = some (Stage1.TestToken.tokenTransferOffer o) ∧
                o.transfer.sender = p ∧
                  o.transfer.receiver = c.requester ∧
                    o.transfer.instrumentId = i ∧ Stage1.balance p i s' = Stage1.balance p i s - o.transfer.amount
-/
#guard_msgs in
#check @Stage1.ownership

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
info: def Stage1.transferHoldingView : Stage1.Transfer → Stage1.HoldingView :=
fun transfer =>
  { owner := transfer.sender, instrumentId := transfer.instrumentId, amount := transfer.amount,
    lock :=
      some
        { holders := [transfer.sender, transfer.instrumentId.admin], expiresAt := some transfer.executeBefore,
          expiresAfter := none, context := some ("transfer to " ++ Daml.showParty transfer.receiver) } }
-/
#guard_msgs in
#print Stage1.transferHoldingView

/--
info: 'Stage1.ownership' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Stage1.ownership

-- Stage 1: total supply (agreed 2026-11-15). Proved from the same key lemma,
-- in its general form `Stage1.applyCommit_weight` (not pinned).

/--
info: Stage1.total_supply : ∀ (i : Stage1.InstrumentId) {s s' : Stage1.State}
  {c : Ledger.Commit Stage1.TestToken Stage1.Choice} {tx : Stage1.Action},
  Ledger.Reachable Stage1.TestToken Stage1.Choice s →
    Ledger.applyCommit s c = Except.ok (s', tx) →
      Stage1.supply i s' = Stage1.supply i s ∨
        c.requester = i.admin ∧
          ∃ h,
            h.instrumentId = i ∧
              h.owner = i.admin ∧
                ((∃ t,
                    c.cmd = Ledger.Cmd.create t ∧
                      Stage1.holdingView? t = some h ∧ Stage1.supply i s' = Stage1.supply i s + h.amount) ∨
                  ∃ cid t,
                    c.cmd = Ledger.Cmd.archive cid ∧
                      Ledger.State.lookup s cid = some t ∧
                        Stage1.holdingView? t = some h ∧ Stage1.supply i s' = Stage1.supply i s - h.amount)
-/
#guard_msgs in
#check @Stage1.total_supply

/--
info: def Stage1.supply : Stage1.InstrumentId → Stage1.State → Daml.Decimal :=
fun i s =>
  (List.map
      (fun x =>
        match x with
        | (fst, t) => Stage1.supplyOf i t)
      s.active).sum
-/
#guard_msgs in
#print Stage1.supply

/--
info: def Stage1.supplyOf : Stage1.InstrumentId → Stage1.TestToken → Daml.Decimal :=
fun i t =>
  match Stage1.holdingView? t with
  | some h => if h.instrumentId = i then h.amount else 0
  | none => 0
-/
#guard_msgs in
#print Stage1.supplyOf

/--
info: 'Stage1.total_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Stage1.total_supply

-- Stage 1: consent to offers (agreed 2026-11-15). Stated over `Ledger.Run`
-- and `Ledger.Action.nodes` (ledger model, reviewed through commits).

/--
info: @Stage1.offer_consent : ∀ {hist : List (Ledger.Commit Stage1.TestToken Stage1.Choice × Stage1.Action)}
  {s : Stage1.State},
  Ledger.Run Stage1.TestToken Stage1.Choice hist s →
    ∀ {cid : Ledger.ContractId} {o : Stage1.TokenTransferOffer},
      Ledger.State.lookup s cid = some (Stage1.TestToken.tokenTransferOffer o) →
        ∃ c tx,
          (c, tx) ∈ hist ∧
            Stage1.Creates tx cid (Stage1.TestToken.tokenTransferOffer o) ∧
              c.requester = o.transfer.sender ∧ Stage1.NamesTransfer c.cmd o.transfer
-/
#guard_msgs in
#check @Stage1.offer_consent

/--
info: def Stage1.Creates : Stage1.Action → Ledger.ContractId → Stage1.TestToken → Prop :=
fun tx cid t => Ledger.Action.create cid t ∈ Ledger.Action.nodes tx
-/
#guard_msgs in
#print Stage1.Creates

/--
info: def Stage1.NamesTransfer : Stage1.Cmd → Stage1.Transfer → Prop :=
fun cmd transfer =>
  cmd = Ledger.Cmd.create (Stage1.TestToken.tokenTransferOffer { transfer := transfer }) ∧
      transfer.sender = transfer.instrumentId.admin ∨
    ∃ rulesCid,
      cmd = Ledger.Cmd.exercise rulesCid (Stage1.Choice.TransferFactory_Transfer transfer.instrumentId.admin transfer)
-/
#guard_msgs in
#print Stage1.NamesTransfer

/--
info: 'Stage1.offer_consent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Stage1.offer_consent
