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


-- Stage 1: transfers refine the escrow spec (agreed 2026-11-15: "OK, let's pin it").
-- The headline characterisation of transfers; docs/stage1-escrow.md.

/--
info: @Stage1.refines : ∀ {s s' : Stage1.State} {c : Ledger.Commit Stage1.TestToken Stage1.Choice} {tx : Stage1.Action},
  Ledger.Reachable Stage1.TestToken Stage1.Choice s →
    Ledger.applyCommit s c = Except.ok (s', tx) →
      Stage1.Escrow.Step (Stage1.abstraction s) c.requester (Stage1.abstraction s')
-/
#guard_msgs in
#check @Stage1.refines

/--
info: structure Stage1.Escrow.State : Type
number of parameters: 0
fields:
  Stage1.Escrow.State.free : Daml.Party → Stage1.InstrumentId → Daml.Decimal
  Stage1.Escrow.State.pending : Ledger.ContractId → Option Stage1.Transfer
  Stage1.Escrow.State.nextId : Ledger.ContractId
constructor:
  Stage1.Escrow.State.mk (free : Daml.Party → Stage1.InstrumentId → Daml.Decimal)
    (pending : Ledger.ContractId → Option Stage1.Transfer) (nextId : Ledger.ContractId) : Stage1.Escrow.State
-/
#guard_msgs in
#print Stage1.Escrow.State

/--
info: inductive Stage1.Escrow.Step : Stage1.Escrow.State → Daml.Party → Stage1.Escrow.State → Prop
number of parameters: 1
constructors:
Stage1.Escrow.Step.stutter : ∀ (A : Stage1.Escrow.State) (p : Daml.Party) (n : Ledger.ContractId),
  A.nextId ≤ n → Stage1.Escrow.Step A p { free := A.free, pending := A.pending, nextId := n }
Stage1.Escrow.Step.instruct : ∀ (A : Stage1.Escrow.State) (cid : Ledger.ContractId) (t : Stage1.Transfer)
  (n : Ledger.ContractId),
  A.nextId ≤ cid →
    cid < n →
      t.sender ≠ t.receiver →
        0 < t.amount →
          t.amount ≤ A.free t.sender t.instrumentId →
            Stage1.Escrow.Step A t.sender
              { free := Stage1.Escrow.credit A.free t.sender t.instrumentId (-t.amount),
                pending := Stage1.Escrow.put A.pending cid t, nextId := n }
Stage1.Escrow.Step.accept : ∀ (A : Stage1.Escrow.State) (cid : Ledger.ContractId) (t : Stage1.Transfer)
  (n : Ledger.ContractId),
  A.pending cid = some t →
    A.nextId ≤ n →
      Stage1.Escrow.Step A t.receiver
        { free := Stage1.Escrow.credit A.free t.receiver t.instrumentId t.amount,
          pending := Stage1.Escrow.drop A.pending cid, nextId := n }
Stage1.Escrow.Step.reject : ∀ (A : Stage1.Escrow.State) (cid : Ledger.ContractId) (t : Stage1.Transfer)
  (n : Ledger.ContractId),
  A.pending cid = some t →
    A.nextId ≤ n →
      Stage1.Escrow.Step A t.receiver
        { free := Stage1.Escrow.credit A.free t.sender t.instrumentId t.amount,
          pending := Stage1.Escrow.drop A.pending cid, nextId := n }
Stage1.Escrow.Step.withdraw : ∀ (A : Stage1.Escrow.State) (cid : Ledger.ContractId) (t : Stage1.Transfer)
  (n : Ledger.ContractId),
  A.pending cid = some t →
    A.nextId ≤ n →
      Stage1.Escrow.Step A t.sender
        { free := Stage1.Escrow.credit A.free t.sender t.instrumentId t.amount,
          pending := Stage1.Escrow.drop A.pending cid, nextId := n }
Stage1.Escrow.Step.mint : ∀ (A : Stage1.Escrow.State) (i : Stage1.InstrumentId) (a : Daml.Decimal)
  (n : Ledger.ContractId),
  0 < a →
    A.nextId ≤ n →
      Stage1.Escrow.Step A i.admin
        { free := Stage1.Escrow.credit A.free i.admin i a, pending := A.pending, nextId := n }
Stage1.Escrow.Step.burn : ∀ (A : Stage1.Escrow.State) (i : Stage1.InstrumentId) (a : Daml.Decimal)
  (n : Ledger.ContractId),
  0 < a →
    a ≤ A.free i.admin i →
      A.nextId ≤ n →
        Stage1.Escrow.Step A i.admin
          { free := Stage1.Escrow.credit A.free i.admin i (-a), pending := A.pending, nextId := n }
Stage1.Escrow.Step.mintOffer : ∀ (A : Stage1.Escrow.State) (cid : Ledger.ContractId) (t : Stage1.Transfer)
  (n : Ledger.ContractId),
  t.sender = t.instrumentId.admin →
    A.nextId ≤ cid →
      cid < n →
        0 < t.amount →
          Stage1.Escrow.Step A t.sender { free := A.free, pending := Stage1.Escrow.put A.pending cid t, nextId := n }
Stage1.Escrow.Step.burnOffer : ∀ (A : Stage1.Escrow.State) (cid : Ledger.ContractId) (t : Stage1.Transfer)
  (n : Ledger.ContractId),
  t.sender = t.instrumentId.admin →
    A.pending cid = some t →
      A.nextId ≤ n →
        Stage1.Escrow.Step A t.sender { free := A.free, pending := Stage1.Escrow.drop A.pending cid, nextId := n }
-/
#guard_msgs in
#print Stage1.Escrow.Step

/--
info: def Stage1.Escrow.credit : (Daml.Party → Stage1.InstrumentId → Daml.Decimal) →
  Daml.Party → Stage1.InstrumentId → Daml.Decimal → Daml.Party → Stage1.InstrumentId → Daml.Decimal :=
fun f p i a q j => if q = p ∧ j = i then f q j + a else f q j
-/
#guard_msgs in
#print Stage1.Escrow.credit

/--
info: def Stage1.Escrow.put : (Ledger.ContractId → Option Stage1.Transfer) →
  Ledger.ContractId → Stage1.Transfer → Ledger.ContractId → Option Stage1.Transfer :=
fun m cid t c => if c = cid then some t else m c
-/
#guard_msgs in
#print Stage1.Escrow.put

/--
info: def Stage1.Escrow.drop : (Ledger.ContractId → Option Stage1.Transfer) →
  Ledger.ContractId → Ledger.ContractId → Option Stage1.Transfer :=
fun m cid c => if c = cid then none else m c
-/
#guard_msgs in
#print Stage1.Escrow.drop

/--
info: def Stage1.Escrow.State.init : Stage1.Escrow.State :=
{ free := fun x x_1 => 0, pending := fun x => none, nextId := 0 }
-/
#guard_msgs in
#print Stage1.Escrow.State.init

/--
info: def Stage1.abstraction : Stage1.State → Stage1.Escrow.State :=
fun s =>
  { free := fun p i => Ledger.State.sumBy (Stage1.freeOf p i) s,
    pending := fun cid => (Ledger.State.lookup s cid).bind Stage1.transferOf?, nextId := s.nextId }
-/
#guard_msgs in
#print Stage1.abstraction

/--
info: def Stage1.freeOf : Daml.Party → Stage1.InstrumentId → Stage1.TestToken → Daml.Decimal :=
fun p i x =>
  match x with
  | Stage1.TestToken.token tok => if tok.holding.owner = p ∧ tok.holding.instrumentId = i then tok.holding.amount else 0
  | x => 0
-/
#guard_msgs in
#print Stage1.freeOf

/--
info: def Stage1.transferOf? : Stage1.TestToken → Option Stage1.Transfer :=
fun x =>
  match x with
  | Stage1.TestToken.tokenTransferOffer o => some o.transfer
  | x => none
-/
#guard_msgs in
#print Stage1.transferOf?

/--
info: 'Stage1.refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Stage1.refines


-- Stage 1: an offer is settled at most once (agreed 2026-11-15), a corollary of
-- `refines`. `Ledger.Follows` is pinned here because the statement depends on it.

/--
info: @Stage1.settle_once : ∀ {s₀ s₁ s₂ s₃ : Stage1.State} {c₁ c₂ : Ledger.Commit Stage1.TestToken Stage1.Choice}
  {tx₁ tx₂ : Stage1.Action} {cid : Ledger.ContractId} {ch₁ ch₂ : Stage1.Choice},
  Ledger.Reachable Stage1.TestToken Stage1.Choice s₀ →
    Ledger.applyCommit s₀ c₁ = Except.ok (s₁, tx₁) →
      c₁.cmd = Ledger.Cmd.exercise cid ch₁ →
        Stage1.Settles ch₁ →
          Ledger.Follows Stage1.TestToken Stage1.Choice s₁ s₂ →
            Ledger.applyCommit s₂ c₂ = Except.ok (s₃, tx₂) →
              c₂.cmd = Ledger.Cmd.exercise cid ch₂ → Stage1.Settles ch₂ → False
-/
#guard_msgs in
#check @Stage1.settle_once

/--
info: def Stage1.Settles : Stage1.Choice → Prop :=
fun ch =>
  ch = Stage1.Choice.TransferInstruction_Accept ∨
    ch = Stage1.Choice.TransferInstruction_Reject ∨ ch = Stage1.Choice.TransferInstruction_Withdraw
-/
#guard_msgs in
#print Stage1.Settles

/--
info: inductive Ledger.Follows : (T Ch : Type) →
  [Ledger.Template T] → [Ledger.Choices T Ch] → Ledger.State T → Ledger.State T → Prop
number of parameters: 4
constructors:
Ledger.Follows.refl : ∀ {T Ch : Type} [inst : Ledger.Template T] [inst_1 : Ledger.Choices T Ch] (s : Ledger.State T),
  Ledger.Follows T Ch s s
Ledger.Follows.step : ∀ {T Ch : Type} [inst : Ledger.Template T] [inst_1 : Ledger.Choices T Ch]
  {s s' s'' : Ledger.State T} {tx : Ledger.Action T Ch} (c : Ledger.Commit T Ch),
  Ledger.applyCommit s c = Except.ok (s', tx) → Ledger.Follows T Ch s' s'' → Ledger.Follows T Ch s s''
-/
#guard_msgs in
#print Ledger.Follows

/--
info: 'Stage1.settle_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Stage1.settle_once
