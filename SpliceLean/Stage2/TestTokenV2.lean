import SpliceLean.Daml.Helpers

/-!
# Stage 2: `TestTokenV2`, the V1 transfer path

The mirror of `daml/stage2/daml/Splice/Testing/Tokens/TestTokenV2.daml`, the
stripped-down module reviewed at commit `a4e2d73`: TestTokenV2's V1 transfer
path, interfaces inlined, accounts controlled by their owner alone, and the
upstream bugs B1-B3 fixed (`docs/upstream-bugs.md`). That module's header
lists every stripping decision. Citations point to the original Splice 0.10.2
sources under `_refs/splice/token-standard/`:

* TV2 = `examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2.daml`
* TR  = `examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml`
* HO  = `examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Holding.daml`
* H2  = `splice-api-token-holding-v2/daml/Splice/Api/Token/HoldingV2.daml`
* TI1 = `splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml`
* UT, UC = `splice-token-standard-utils/.../Internal/{Transfers,Conversions}.daml`

Every active `TokenTransferOffer` is in the authorization state Authorized
(see the Daml module's header), so its state is not recorded.
-/

namespace Stage2

open Daml Ledger

-- Types (inlined from H2, TI1, TI2)

/-- Daml: splice/token-standard/splice-api-token-holding-v2/daml/Splice/Api/Token/HoldingV2.daml:L12-L20 -/
structure InstrumentId where
  admin : Party
  id : Text
  deriving DecidableEq, Repr

/-- An account, owner only (provider and id are stripped with the
authorization model). `none` is a special account: the mint account.
Daml: splice/token-standard/splice-api-token-holding-v2/daml/Splice/Api/Token/HoldingV2.daml:L26-L34 -/
structure Account where
  owner : Option Party
  deriving DecidableEq, Repr

/-- Daml: splice/token-standard/splice-api-token-holding-v2/daml/Splice/Api/Token/HoldingV2.daml:L48-L61 -/
structure Lock where
  holders : List Party
  expiresAt : Option Time
  expiresAfter : Option RelTime
  context : Option Text
  deriving DecidableEq, Repr

/-- Without `meta`.
Daml: splice/token-standard/splice-api-token-holding-v2/daml/Splice/Api/Token/HoldingV2.daml:L74-L87 -/
structure HoldingView where
  account : Account
  instrumentId : InstrumentId
  amount : Decimal
  lock : Option Lock
  deriving DecidableEq, Repr

/-- The V1 transfer, as V1 callers submit it. Without `meta`; the inputs at
the closed `Holding` (`ContractId Token`).
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L13-L43 -/
structure TransferV1 where
  sender : Party
  receiver : Party
  amount : Decimal
  instrumentId : InstrumentId
  requestedAt : Time
  executeBefore : Time
  inputHoldingCids : List ContractId
  deriving DecidableEq, Repr

/-- The V2 transfer, between accounts. Without `meta`.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v2/daml/Splice/Api/Token/TransferInstructionV2.daml:L14 -/
structure Transfer where
  sender : Account
  receiver : Account
  amount : Decimal
  instrumentId : InstrumentId
  requestedAt : Time
  executeBefore : Time
  inputHoldingCids : List ContractId
  deriving DecidableEq, Repr

-- Templates

/-- A holding, owned by an account.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Holding.daml:L20-L29 -/
structure Token where
  holding : HoldingView
  deriving DecidableEq, Repr

/-- A transfer instruction, in state Authorized. Not a holding: the offered
amount is the locked token in `transfer.inputHoldingCids` (none for a mint
offer, whose amount is `mintAmount`).
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml:L29-L38 -/
structure TokenTransferOffer where
  transfer : Transfer
  mintAmount : Decimal
  deriving DecidableEq, Repr

/-- The rules: the V1 transfer factory and minting by offer.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2.daml:L43-L45 -/
structure TokenRules where
  admin : Party
  deriving DecidableEq, Repr

/-- A contract of one of the three templates.
Model: the target templates of Stage 2, as one type -/
inductive TestToken where
  | token (t : Token)
  | tokenTransferOffer (o : TokenTransferOffer)
  | tokenRules (r : TokenRules)
  deriving DecidableEq, Repr

-- Accounts and conversions (UC, owner-only accounts)

/-- The principal of an account: its owner, or the admin for a special account.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Conversions.daml:L158-L159 -/
def accountPrincipal (admin : Party) (account : Account) : Party :=
  account.owner.getD admin

/-- The account's parties: its principal (no provider).
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Conversions.daml:L175-L179 -/
def accountParties (admin : Party) (account : Account) : List Party :=
  [accountPrincipal admin account]

/-- The basic account of an owner.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Conversions.daml:L162-L163 -/
def basicAccount (owner : Party) : Account := ⟨some owner⟩

/-- The mint account: a special account, without owner.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Events.daml:L59-L63 -/
def mintAccount : Account := ⟨none⟩

/-- The party that stands for a special account in V1 views.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Conversions.daml:L146-L149 -/
def specialAccountOwnerStubV1 : Party :=
  "cip-112_no-owner::1220000000000000000000000000000000000000000000000000000000000000abcd"

/-- Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Conversions.daml:L153-L154 -/
def accountOwnerForV1 (account : Account) : Party :=
  account.owner.getD specialAccountOwnerStubV1

/-- `upcast` of a V1 transfer, without account metadata: basic accounts, the
stub party standing for the mint account.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Transfers.daml:L104-L117 -/
def upcastTransfer (v1 : TransferV1) : Transfer :=
  let accountFromV1 (p : Party) : Account :=
    if p = specialAccountOwnerStubV1 then mintAccount else basicAccount p
  { sender := accountFromV1 v1.sender, receiver := accountFromV1 v1.receiver,
    amount := v1.amount, instrumentId := v1.instrumentId, requestedAt := v1.requestedAt,
    executeBefore := v1.executeBefore, inputHoldingCids := v1.inputHoldingCids }

/-- `isValidTransferV2`, without the metadata checks.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Transfers.daml:L49-L55 -/
def isValidTransfer (t : Transfer) : Bool :=
  decide (0 < t.amount) && decide (t.requestedAt ≤ t.executeBefore)

/-- `show` on an account, as Daml's derived `Show` prints it.
Model: the text of a lock's `context`, which nothing inspects -/
def showAccount (a : Account) : Text :=
  match a.owner with
  | some p => "Account {owner = Some " ++ showParty p ++ "}"
  | none => "Account {owner = None}"

/-- The `signatory` clauses.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Holding.daml:L23 -/
def TestToken.signatories : TestToken → List Party
  | .token t => accountParties t.holding.instrumentId.admin t.holding.account ++
      [t.holding.instrumentId.admin]                                           -- HO:23
  | .tokenTransferOffer o => accountParties o.transfer.instrumentId.admin o.transfer.sender ++
      [o.transfer.instrumentId.admin]                                          -- TR:37
  | .tokenRules r => [r.admin]                                                 -- TV2:45

/-- The `observer` clauses.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml:L38 -/
def TestToken.observers : TestToken → List Party
  | .token _ => []
  | .tokenTransferOffer o => accountParties o.transfer.instrumentId.admin o.transfer.receiver
  | .tokenRules _ => []

/-- The `ensure` clauses.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Holding.daml:L25-L27 -/
def TestToken.ensure : TestToken → Bool
  | .token t => decide (0 < t.holding.amount) && t.holding.account.owner.isSome  -- HO:25-27
  | .tokenTransferOffer o => isValidTransfer o.transfer                         -- TR:36
  | .tokenRules _ => true

instance : Template TestToken where
  signatories := TestToken.signatories
  observers := TestToken.observers
  ensure := TestToken.ensure

-- Choices

/-- The choices: V1's transfer factory and transfer instruction, and
minting by offer. Without `extraArgs`.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L123-L212 -/
inductive Choice where
  /-- TI1:200 -/
  | TransferFactory_PublicFetch (expectedAdmin : Party) (actor : Party)
  /-- TI1:181 -/
  | TransferFactory_Transfer (expectedAdmin : Party) (transfer : TransferV1)
  /-- TV2:115 -/
  | TokenRules_OfferMint (receiver : Account) (amount : Decimal) (instrumentId : InstrumentId)
      (offeredAt : Time)
  /-- TI1:123 -/
  | TransferInstruction_Accept
  /-- TI1:138 -/
  | TransferInstruction_Reject
  /-- TI1:149 -/
  | TransferInstruction_Withdraw
  /-- TI1:157 -/
  | TransferInstruction_Update (extraActors : List Party)
  deriving DecidableEq, Repr

/-- Model: abbreviations -/
abbrev Cmd := Ledger.Cmd TestToken Choice
/-- Model: abbreviations -/
abbrev Action := Ledger.Action TestToken Choice
/-- Model: abbreviations -/
abbrev State := Ledger.State TestToken
/-- Model: abbreviations -/
abbrev Update := Ledger.Update TestToken Choice

/-- Seven days, in microseconds.
Daml: daml/sdk/compiler/damlc/daml-stdlib-src/DA/Time.daml:L77-L78 -/
def sevenDays : RelTime := 7 * 24 * 60 * 60 * 1000000

/-- The sender's holding for a transfer: the amount, unlocked.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml:L323-L329 -/
def senderHoldingFromTransfer (t : Transfer) : HoldingView :=
  { account := t.sender, amount := t.amount, instrumentId := t.instrumentId, lock := none }

/-- Fetch an input token, check its instrument and account and that it is
locked, and archive it.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Holding.daml:L38-L45 -/
def fetchAndArchiveLockedToken (expectedInstrumentId : InstrumentId) (expectedOwner : Account)
    (cid : ContractId) : Update Token := do
  match ← Ledger.Update.fetch (Ch := Choice) cid with
  | .token token => do
    require' "inputHolding.instrumentId" "is not equal to" "expectedInstrumentId"
      (token.holding.instrumentId == expectedInstrumentId)
    require' "inputHolding.account" "is not equal to" "expectedOwner"
      (token.holding.account == expectedOwner)
    require "Token is locked" token.holding.lock.isSome
    Ledger.Update.archive cid
    pure token
  | _ => Ledger.Update.fail "wrongly typed contract"

/-- Fetch an input token, check its instrument and account and that it is
unlocked or its lock has expired, and archive it.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Holding.daml:L47-L57 -/
def fetchAndArchiveUnlockedToken (expectedInstrumentId : InstrumentId) (expectedOwner : Account)
    (cid : ContractId) : Update Token := do
  match ← Ledger.Update.fetch (Ch := Choice) cid with
  | .token token => do
    require' "inputHolding.instrumentId" "is not equal to" "expectedInstrumentId"
      (token.holding.instrumentId == expectedInstrumentId)
    require' "inputHolding.account" "is not equal to" "expectedOwner"
      (token.holding.account == expectedOwner)
    match token.holding.lock with
    | none => pure ()
    | some lock =>
      match lock.expiresAt with
      | none => Ledger.Update.fail "input holding is locked indefinitely, cannot be used for transfer"
      | some expiresAt => assertDeadlineExceeded "input holding lock expiresAt" expiresAt
    Ledger.Update.archive cid
    pure token
  | _ => Ledger.Update.fail "wrongly typed contract"

/-- The two input checks, as one type: locked or unlocked inputs.
Model: `debitHoldings` takes the check as a function argument in Daml -/
inductive InputCheck where
  | locked
  | unlocked
  deriving DecidableEq, Repr

/-- The check, as the Daml function it stands for.
Model: `debitHoldings` takes the check as a function argument in Daml -/
def InputCheck.run : InputCheck → InstrumentId → Account → ContractId → Update Token
  | .locked => fetchAndArchiveLockedToken
  | .unlocked => fetchAndArchiveUnlockedToken

/-- The `forA` loop of `sumAndArchiveHoldings`, by recursion: archive each
input with the check, and sum the amounts.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml:L256-L263 -/
def sumAndArchiveHoldings (check : InputCheck) (instr : InstrumentId) (sender : Account) :
    List ContractId → Update Decimal
  | [] => pure 0
  | cid :: cids => do
    let token ← check.run instr sender cid
    let rest ← sumAndArchiveHoldings check instr sender cids
    pure (token.holding.amount + rest)

/-- Archive the inputs (with the check), and create the sender's change if
they exceed the amount. Minted amounts count as inputs.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml:L265-L279 -/
def debitHoldings (check : InputCheck) (offer : TokenTransferOffer) : Update (List ContractId) := do
  let t := offer.transfer
  let inputAmount ← sumAndArchiveHoldings check t.instrumentId t.sender t.inputHoldingCids
  require' "inputAmount + mintAmount" "is less than" "transfer.amount"
    (decide (inputAmount + offer.mintAmount ≥ t.amount))
  let remainder := inputAmount - t.amount
  if remainder ≤ 0 then pure []
  else do
    let cid ← Ledger.Update.create (Ch := Choice)
      (.token { holding := { senderHoldingFromTransfer t with amount := remainder } })
    pure [cid]

/-- Lock the transferred amount for the sender, until `executeBefore`.
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml:L281-L295 -/
def createLockedInputs (t : Transfer) : Update (List ContractId) := do
  let admin := t.instrumentId.admin
  let lockedCid ← Ledger.Update.create (Ch := Choice)
    (.token { holding := { senderHoldingFromTransfer t with
      lock := some { holders := admin :: accountParties admin t.sender,
                     expiresAt := some t.executeBefore, expiresAfter := none,
                     context := some ("transfer to " ++ showAccount t.receiver) } } })
  pure [lockedCid]

/-- Archive the locked tokens of an offer and return the amount to the
sender, unlocked; nothing for a special account (B3 fixed).
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml:L298-L320 -/
def unlockTokenTransferOffer (offer : TokenTransferOffer) : Update (List ContractId) := do
  let t := offer.transfer
  let _ ← sumAndArchiveHoldings .locked t.instrumentId t.sender t.inputHoldingCids
  if t.sender.owner.isNone then pure []
  else do
    let cid ← Ledger.Update.create (Ch := Choice) (.token { holding := senderHoldingFromTransfer t })
    pure [cid]

/-- Before `executeBefore`, unlock; afterwards the lock has expired and the
token is the sender's again, so leave it alone (B2 fixed).
Model: the fix of upstream bug B2 (docs/upstream-bugs.md) -/
def unlockUnlessExpired (offer : TokenTransferOffer) : Update (List ContractId) := do
  let expired ← Ledger.Update.isLedgerTimeGE offer.transfer.executeBefore
  if expired then pure [] else unlockTokenTransferOffer offer

/-- The V2 transfer for owner-only accounts: debit the unlocked inputs, lock
the amount, and create the offer, or pay a transfer to oneself at once.
`executeBefore` is checked (B1 fixed).
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2.daml:L168-L187 -/
def transferFactory_transfer (admin : Party) (t : Transfer) : Update Unit := do
  require' "transfer.instrumentId.admin" "is not equal to" "transferFactory.admin"
    (t.instrumentId.admin == admin)
  assertDeadlineExceeded "transfer.requestedAt" t.requestedAt
  assertWithinDeadline "transfer.executeBefore" t.executeBefore
  let offer : TokenTransferOffer := { transfer := t, mintAmount := 0 }
  let _ ← debitHoldings .unlocked offer
  let lockedCids ← createLockedInputs t
  let instr : TokenTransferOffer := { offer with transfer := { t with inputHoldingCids := lockedCids } }
  if t.receiver = t.sender then do
    let _ ← debitHoldings .locked instr
    let _ ← Ledger.Update.create (Ch := Choice)
      (.token { holding := { senderHoldingFromTransfer t with account := t.receiver } })
    pure ()
  else do
    let _ ← Ledger.Update.create (Ch := Choice) (.tokenTransferOffer instr)
    pure ()

/-- The controllers of each choice (TI1's controller clauses, V1 views of
the accounts), on the template that has it; none on any other template.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L123-L212 -/
def Choice.controllers : TestToken → Choice → List Party
  | .tokenRules _, .TransferFactory_PublicFetch _ actor => [actor]                      -- TI1:211
  | .tokenRules _, .TransferFactory_Transfer _ transfer => [transfer.sender]            -- TI1:197
  | .tokenRules r, .TokenRules_OfferMint .. => [r.admin]                                -- TV2:122
  | .tokenTransferOffer o, .TransferInstruction_Accept => [accountOwnerForV1 o.transfer.receiver]
  | .tokenTransferOffer o, .TransferInstruction_Reject => [accountOwnerForV1 o.transfer.receiver]
  | .tokenTransferOffer o, .TransferInstruction_Withdraw => [accountOwnerForV1 o.transfer.sender]
  | .tokenTransferOffer o, .TransferInstruction_Update extraActors =>
    o.transfer.instrumentId.admin :: extraActors                                        -- TI1:167
  | _, _ => []

/-- Whether each choice is consuming: the instruction's choices are; the
factory's and `TokenRules_OfferMint` are not.
Daml: splice/token-standard/splice-api-token-transfer-instruction-v1/daml/Splice/Api/Token/TransferInstructionV1.daml:L181 -/
def Choice.consuming : Choice → Bool
  | .TransferFactory_PublicFetch .. => false
  | .TransferFactory_Transfer .. => false
  | .TokenRules_OfferMint .. => false
  | .TransferInstruction_Accept => true
  | .TransferInstruction_Reject => true
  | .TransferInstruction_Withdraw => true
  | .TransferInstruction_Update .. => true

/-- The body of each choice, on the template that has it; on any other
template the exercise fails. Results are discarded (DEVIATIONS.md, D4).
Daml: splice/token-standard/examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml:L50-L62 -/
def Choice.body (_self : ContractId) : TestToken → Choice → Update Unit
  | .tokenRules r, .TransferFactory_PublicFetch expectedAdmin _ =>
    requireMatchExpected "expectedAdmin" expectedAdmin r.admin
  | .tokenRules r, .TransferFactory_Transfer expectedAdmin transfer => do
    requireMatchExpected "arg.expectedAdmin" expectedAdmin r.admin
    transferFactory_transfer r.admin (upcastTransfer transfer)
  | .tokenRules r, .TokenRules_OfferMint receiver amount instrumentId offeredAt => do
    requireMatchExpected "instrumentId.admin" instrumentId.admin r.admin
    assertDeadlineExceeded "offeredAt" offeredAt
    let _ ← Ledger.Update.create (Ch := Choice) (.tokenTransferOffer
      { mintAmount := amount,
        transfer := { sender := mintAccount, receiver, amount, instrumentId,
                      inputHoldingCids := [], requestedAt := offeredAt,
                      executeBefore := offeredAt + sevenDays } })
    pure ()
  | .tokenTransferOffer o, .TransferInstruction_Accept => do
    assertWithinDeadline "transfer.executeBefore" o.transfer.executeBefore
    let _ ← debitHoldings .locked o
    let _ ← Ledger.Update.create (Ch := Choice)
      (.token { holding := { senderHoldingFromTransfer o.transfer with account := o.transfer.receiver } })
    pure ()
  | .tokenTransferOffer o, .TransferInstruction_Reject => do
    let _ ← unlockUnlessExpired o
    pure ()
  | .tokenTransferOffer o, .TransferInstruction_Withdraw => do
    let _ ← unlockUnlessExpired o
    pure ()
  | .tokenTransferOffer _, .TransferInstruction_Update .. =>
    Ledger.Update.fail
      "transferInstruction_updateImpl: update is not used on transfer instruction compatibility wrappers"
  | _, _ => Ledger.Update.fail "wrongly typed contract"

instance : Choices TestToken Choice where
  controllers := Choice.controllers
  consuming := Choice.consuming
  body := Choice.body

end Stage2
