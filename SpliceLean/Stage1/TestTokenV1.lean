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

**Coverage.** The templates and their `Archive` choices, with **zero** other
choices (EXPERIMENT.md, "Coverage of the code"). The choices are added one at
a time, each with its proofs.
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

-- Choices

/-- The choices of the three templates mirrored so far, other than `Archive`:
none yet.
Model: Coverage starts with zero choices (EXPERIMENT.md, "Coverage of the code") -/
inductive Choice where
  deriving DecidableEq, Repr

instance : Choices TestToken Choice where
  controllers _ ch := nomatch ch
  consuming ch := nomatch ch
  body _ _ ch := nomatch ch

/-- The commands, actions and states of Stage 1.
Model: abbreviations -/
abbrev Cmd := Ledger.Cmd TestToken Choice
/-- Model: abbreviations -/
abbrev Action := Ledger.Action TestToken Choice
/-- Model: abbreviations -/
abbrev State := Ledger.State TestToken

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

end Stage1
