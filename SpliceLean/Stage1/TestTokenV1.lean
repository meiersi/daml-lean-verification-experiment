import SpliceLean.Ledger

/-!
# Stage 1: `TestTokenV1`, interfaces inlined

The mirror of `daml/stage1/daml/Splice/Testing/Tokens/TestTokenV1.daml`, the
stripped-down module reviewed at commit `089de67`. Citations point to the
original Splice 0.10.2 sources it was stripped from, under
`_refs/splice/token-standard/`:

* T  = `examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml`
* H  = `splice-api-token-holding-v1/daml/Splice/Api/Token/HoldingV1.daml`
* TI = `splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml`

**Coverage.** The templates and their `Archive` choices, and the other
choices one at a time, each with its proofs (EXPERIMENT.md, "Coverage of the
code"). `Choice` lists those mirrored so far.
-/

namespace Stage1

open Daml Ledger

-- Types (inlined from H and TI)

/-- Daml: splice/token-standard/splice-api-token-holding-v1/daml/Splice/Api/Token/HoldingV1.daml:L12-L21 -/
structure InstrumentId where
  admin : Party
  id : Text
  deriving DecidableEq, Repr

/-- Daml: splice/token-standard/splice-api-token-holding-v1/daml/Splice/Api/Token/HoldingV1.daml:L23-L43 -/
structure Lock where
  holders : List Party
  expiresAt : Option Time
  expiresAfter : Option RelTime
  context : Option Text
  deriving DecidableEq, Repr

/-- Without `meta` (stripped in the Stage 1 Daml).
Daml: splice/token-standard/splice-api-token-holding-v1/daml/Splice/Api/Token/HoldingV1.daml:L49-L62 -/
structure HoldingView where
  owner : Party
  instrumentId : InstrumentId
  amount : Decimal
  lock : Option Lock
  deriving DecidableEq, Repr

/-- `ContractId Holding`, closed over the two implementations of `Holding`:
`Token` and `TokenTransferOffer`.
Daml: splice/token-standard/splice-api-token-holding-v1/daml/Splice/Api/Token/HoldingV1.daml:L46 -/
inductive HoldingCid where
  | TokenCid (cid : ContractId)
  | TokenTransferOfferCid (cid : ContractId)
  deriving DecidableEq, Repr

/-- Without `meta`; `inputHoldingCids` at the closed `HoldingCid`.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L13-L43 -/
structure Transfer where
  sender : Party
  receiver : Party
  amount : Decimal
  instrumentId : InstrumentId
  requestedAt : Time
  executeBefore : Time
  inputHoldingCids : List HoldingCid
  deriving DecidableEq, Repr

-- Templates (T)

/-- A token holding.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L20-L30 -/
structure Token where
  holding : HoldingView
  deriving DecidableEq, Repr

/-- Transfer offer: both the transfer instruction and the holding for the
offered amount.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L37-L43 -/
structure TokenTransferOffer where
  transfer : Transfer
  deriving DecidableEq, Repr

/-- The factory: the rules for how tokens can be transferred.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L150-L153 -/
structure TokenRules where
  admin : Party
  deriving DecidableEq, Repr

/-- A contract of one of the three templates of the module.
Model: the target templates of Stage 1, as one type -/
inductive TestToken where
  | token (t : Token)
  | tokenTransferOffer (o : TokenTransferOffer)
  | tokenRules (r : TokenRules)
  deriving DecidableEq, Repr

/-- The `signatory` clauses.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L26 -/
def TestToken.signatories : TestToken → List Party
  | .token t => [t.holding.owner, t.holding.instrumentId.admin]                -- T:26
  | .tokenTransferOffer o => [o.transfer.sender, o.transfer.instrumentId.admin] -- T:42
  | .tokenRules r => [r.admin]                                                 -- T:153

/-- The `observer` clauses.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L43 -/
def TestToken.observers : TestToken → List Party
  | .token _ => []
  | .tokenTransferOffer o => [o.transfer.receiver] -- T:43
  | .tokenRules _ => []

/-- The `ensure` clauses.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L28-L30 -/
def TestToken.ensure : TestToken → Bool
  | .token t => decide (0 < t.holding.amount) && t.holding.lock.isNone            -- T:28-30
  | .tokenTransferOffer o =>
      decide (0 < o.transfer.amount) && decide (o.transfer.requestedAt ≤ o.transfer.executeBefore) -- T:40
  | .tokenRules _ => true

instance : Template TestToken where
  signatories := TestToken.signatories
  observers := TestToken.observers
  ensure := TestToken.ensure

-- Utils (T)

/-- V1 view of the transfer as a holding.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L297-L307 -/
def transferHoldingView (transfer : Transfer) : HoldingView where
  owner := transfer.sender
  amount := transfer.amount
  instrumentId := transfer.instrumentId
  lock := some {
    holders := [transfer.sender, transfer.instrumentId.admin]
    expiresAt := some transfer.executeBefore
    expiresAfter := none
    context := some ("transfer to " ++ showParty transfer.receiver) }

-- Choices

/-- The choices of the three templates, other than `Archive`, with their
arguments (without `extraArgs`, stripped in the Stage 1 Daml). Mirrored so far:
`TransferFactory_PublicFetch`, `TransferInstruction_Withdraw`, `TransferInstruction_Reject`,
`TransferInstruction_Accept`, `TransferInstruction_Update`,
`TransferFactory_Transfer`: all of them.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L200-L212 -/
inductive Choice where
  /-- TI:200 -/
  | TransferFactory_PublicFetch (expectedAdmin : Party) (actor : Party)
  /-- TI:149 -/
  | TransferInstruction_Withdraw
  /-- TI:138 -/
  | TransferInstruction_Reject
  /-- TI:123 -/
  | TransferInstruction_Accept
  /-- TI:157 -/
  | TransferInstruction_Update (extraActors : List Party)
  /-- TI:181 -/
  | TransferFactory_Transfer (expectedAdmin : Party) (transfer : Transfer)
  deriving DecidableEq, Repr

/-- The commands, actions and states of Stage 1.
Model: abbreviations -/
abbrev Cmd := Ledger.Cmd TestToken Choice
/-- Model: abbreviations -/
abbrev Action := Ledger.Action TestToken Choice
/-- Model: abbreviations -/
abbrev State := Ledger.State TestToken
/-- Model: abbreviations -/
abbrev Update := Ledger.Update TestToken Choice

/-- Without `meta`.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L217-L224 -/
structure TransferFactoryView where
  admin : Party
  deriving DecidableEq, Repr

/-- The output of a transfer instruction step. `ContractId TransferInstruction`
is closed to its one implementation, `TokenTransferOffer`.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L58-L74 -/
inductive TransferInstructionResult_Output where
  | TransferInstructionResult_Pending (transferInstructionCid : ContractId)
  | TransferInstructionResult_Completed (receiverHoldingCids : List HoldingCid)
  | TransferInstructionResult_Failed
  deriving DecidableEq, Repr

/-- Without `meta`.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L46-L55 -/
structure TransferInstructionResult where
  output : TransferInstructionResult_Output
  senderChangeCids : List HoldingCid
  deriving DecidableEq, Repr

/-- `TransferFactory_PublicFetch` on `TokenRules`: return the view.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L160-L162 -/
def TokenRules.transferFactory_publicFetch (rules : TokenRules) : Update TransferFactoryView :=
  pure { admin := rules.admin }

/-- `TransferInstruction_Withdraw` on `TokenTransferOffer`: return the offered
amount to the sender, unlocked.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L64-L70 -/
def TokenTransferOffer.transferInstruction_withdraw (offer : TokenTransferOffer) :
    Update TransferInstructionResult := do
  let tokenCid ← Ledger.Update.create (Ch := Choice)
    (.token { holding := { transferHoldingView offer.transfer with lock := none } })
  pure { output := .TransferInstructionResult_Failed, senderChangeCids := [.TokenCid tokenCid] }

/-- `TransferInstruction_Reject` on `TokenTransferOffer`: return the offered
amount to the sender, unlocked.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L72-L78 -/
def TokenTransferOffer.transferInstruction_reject (offer : TokenTransferOffer) :
    Update TransferInstructionResult := do
  let tokenCid ← Ledger.Update.create (Ch := Choice)
    (.token { holding := { transferHoldingView offer.transfer with lock := none } })
  pure { output := .TransferInstructionResult_Failed, senderChangeCids := [.TokenCid tokenCid] }

/-- `TransferInstruction_Accept` on `TokenTransferOffer`: create the offered
amount for the receiver, unlocked.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L83-L91 -/
def TokenTransferOffer.transferInstruction_accept (offer : TokenTransferOffer) :
    Update TransferInstructionResult := do
  let tokenCid ← Ledger.Update.create (Ch := Choice)
    (.token { holding := { transferHoldingView offer.transfer with
      owner := offer.transfer.receiver, lock := none } })
  pure { senderChangeCids := [],
          output := .TransferInstructionResult_Completed [.TokenCid tokenCid] }

/-- `TransferInstruction_Update` on `TokenTransferOffer`: not supported.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L80-L81 -/
def TokenTransferOffer.transferInstruction_update (_offer : TokenTransferOffer) :
    Update TransferInstructionResult :=
  Ledger.Update.fail "V1.TransferInstruction_Update: not supported by TokenTransferOffer"

-- Requirement helpers (U, and DA.Assert)

/-- Fail with the same message as U's `require` unless the condition holds.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Choices.daml:L58-L60 -/
def require (msg : Text) (invariant : Bool) : Update Unit :=
  if invariant then pure ()
  else Ledger.Update.fail ("The requirement '" ++ msg ++ "' was not met.")

/-- U's `requireMatchExpected (desc, actual) expected`. The message is the
first line of U's; the shown values are omitted (DEVIATIONS.md, D11).
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Choices.daml:L127-L128 -/
def requireMatchExpected {α : Type} [DecidableEq α] (desc : Text) (actual expected : α) :
    Update Unit :=
  if actual = expected then pure ()
  else Ledger.Update.fail ("'" ++ desc ++ "' is not equal to 'expected value'.")

/-- `assertDeadlineExceeded`: fail unless the ledger time is at or after the
deadline.
Daml: daml/sdk/compiler/damlc/daml-stdlib-src/DA/Assert.daml:L78-L86 -/
def assertDeadlineExceeded (name : Text) (deadline : Time) : Update Unit := do
  let exceeded ← Ledger.Update.isLedgerTimeGE deadline
  if exceeded then pure ()
  else Ledger.Update.fail ("Ledger time is strictly before deadline '" ++ name ++ "'")

/-- `assertWithinDeadline`: fail if the ledger time is at or after the
deadline.
Daml: daml/sdk/compiler/damlc/daml-stdlib-src/DA/Assert.daml:L66-L74 -/
def assertWithinDeadline (name : Text) (deadline : Time) : Update Unit := do
  let exceeded ← Ledger.Update.isLedgerTimeGE deadline
  if exceeded then Ledger.Update.fail ("Ledger time is at or past deadline '" ++ name ++ "'")
  else pure ()

-- Holdings (closed `Holding` interface)

/-- `fetch` on a `ContractId Holding`, then `view`, closed over the two
implementations.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L262-L263 -/
def fetchHoldingView : HoldingCid → Update HoldingView
  | .TokenCid cid => do
    match ← Ledger.Update.fetch (Ch := Choice) cid with
    | .token t => pure t.holding
    | _ => Ledger.Update.fail "wrongly typed contract"
  | .TokenTransferOfferCid cid => do
    match ← Ledger.Update.fetch (Ch := Choice) cid with
    | .tokenTransferOffer o => pure (transferHoldingView o.transfer)
    | _ => Ledger.Update.fail "wrongly typed contract"

/-- `archive` on a `ContractId Holding`. The template is not checked again:
the code archives only ids it has just fetched with `fetchHoldingView`.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L267 -/
def archiveHolding : HoldingCid → Update Unit
  | .TokenCid cid => Ledger.Update.archive cid
  | .TokenTransferOfferCid cid => Ledger.Update.archive cid

/-- The `forA` loop of `consumeHoldingAmount`, by recursion: fetch each input,
check owner, instrument and lock, archive it, and collect its amount.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L261-L268 -/
def consumeInputs (sender : Party) (instrumentId : InstrumentId) :
    List HoldingCid → Update (List Decimal)
  | [] => pure []
  | cid :: cids => do
    let holdingView ← fetchHoldingView cid
    requireMatchExpected "holding owner" holdingView.owner sender
    requireMatchExpected "holding.instrumentId" holdingView.instrumentId instrumentId
    requireMatchExpected "holding.lock" holdingView.lock none
    archiveHolding cid
    let amounts ← consumeInputs sender instrumentId cids
    pure (holdingView.amount :: amounts)

/-- Consume the inputs, and create the change for the sender, if any. The
result is `ContractId Token`; in T it is the same contract as a
`ContractId Holding`.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L259-L280 -/
def consumeHoldingAmount (sender : Party) (inputCids : List HoldingCid) (amount : Decimal)
    (instrumentId : InstrumentId) : Update (Option ContractId) := do
  let inputAmounts ← consumeInputs sender instrumentId inputCids
  let totalAmount := inputAmounts.sum
  if !decide (totalAmount ≥ amount) then
    Ledger.Update.fail "'input amount' is less than 'transfer.amount'."
  else do
    let remainder := totalAmount - amount
    if remainder = 0 then pure none
    else do
      let cid ← Ledger.Update.create (Ch := Choice)
        (.token { holding := { owner := sender, amount := remainder, instrumentId, lock := none } })
      pure (some cid)

/-- `TransferFactory_Transfer` on `TokenRules`: validate the transfer, consume
the inputs, and create a self-transfer token or an offer.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L164-L198 -/
def TokenRules.transferFactory_transfer (rules : TokenRules) (expectedAdmin : Party)
    (transfer : Transfer) : Update TransferInstructionResult := do
  requireMatchExpected "expectedAdmin" expectedAdmin rules.admin
  require "Instrument-admin must match the factory" (transfer.instrumentId.admin == rules.admin)
  require "Amount must be positive" (decide (transfer.amount > 0))
  assertDeadlineExceeded "Transfer.requestedAt" transfer.requestedAt
  assertWithinDeadline "Transfer.executeBefore" transfer.executeBefore
  let optSenderChangeCid ← consumeHoldingAmount transfer.sender transfer.inputHoldingCids
    transfer.amount transfer.instrumentId
  let senderChangeCids := (optSenderChangeCid.map HoldingCid.TokenCid).toList
  if transfer.receiver = transfer.sender then do
    let splitCid ← Ledger.Update.create (Ch := Choice)
      (.token { holding := { transferHoldingView transfer with lock := none } })
    pure { senderChangeCids,
            output := .TransferInstructionResult_Completed [.TokenCid splitCid] }
  else do
    let instrCid ← Ledger.Update.create (Ch := Choice) (.tokenTransferOffer { transfer })
    pure { senderChangeCids, output := .TransferInstructionResult_Pending instrCid }

/-- The controllers of each choice (TI's `controller` clauses), on the template
that has it; none (so the exercise fails) on any other template.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L211 -/
def Choice.controllers : TestToken → Choice → List Party
  | .tokenRules _, .TransferFactory_PublicFetch _ actor => [actor]  -- TI:211
  | .tokenTransferOffer o, .TransferInstruction_Withdraw => [o.transfer.sender]  -- TI:154
  | .tokenTransferOffer o, .TransferInstruction_Reject => [o.transfer.receiver]  -- TI:146
  | .tokenTransferOffer o, .TransferInstruction_Accept => [o.transfer.receiver]  -- TI:135
  | .tokenTransferOffer o, .TransferInstruction_Update extraActors =>
    o.transfer.instrumentId.admin :: extraActors  -- TI:167
  | .tokenRules _, .TransferFactory_Transfer _ transfer => [transfer.sender]  -- TI:197
  | _, _ => []

/-- Whether each choice is consuming (TI's choice declarations).
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L200 -/
def Choice.consuming : Choice → Bool
  | .TransferFactory_PublicFetch .. => false  -- TI:200, nonconsuming
  | .TransferInstruction_Withdraw => true     -- TI:149
  | .TransferInstruction_Reject => true       -- TI:138
  | .TransferInstruction_Accept => true       -- TI:123
  | .TransferInstruction_Update .. => true    -- TI:157
  | .TransferFactory_Transfer .. => false     -- TI:181, nonconsuming

/-- The body of each choice, on the template that has it; on any other
template the exercise fails, as a wrongly typed exercise does in Daml.
Results are discarded (DEVIATIONS.md, D4).
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L155-L162 -/
def Choice.body (_self : ContractId) : TestToken → Choice → Update Unit
  | .tokenRules r, .TransferFactory_PublicFetch .. => do
    let _ ← r.transferFactory_publicFetch
    pure ()
  | .tokenTransferOffer o, .TransferInstruction_Withdraw => do
    let _ ← o.transferInstruction_withdraw
    pure ()
  | .tokenTransferOffer o, .TransferInstruction_Reject => do
    let _ ← o.transferInstruction_reject
    pure ()
  | .tokenTransferOffer o, .TransferInstruction_Accept => do
    let _ ← o.transferInstruction_accept
    pure ()
  | .tokenTransferOffer o, .TransferInstruction_Update .. => do
    let _ ← o.transferInstruction_update
    pure ()
  | .tokenRules r, .TransferFactory_Transfer expectedAdmin transfer => do
    let _ ← r.transferFactory_transfer expectedAdmin transfer
    pure ()
  | _, _ => Ledger.Update.fail "wrongly typed contract"

instance : Choices TestToken Choice where
  controllers := Choice.controllers
  consuming := Choice.consuming
  body := Choice.body

end Stage1
