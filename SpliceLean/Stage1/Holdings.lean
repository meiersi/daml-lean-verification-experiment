import SpliceLean.Stage1.TestTokenV1
import SpliceLean.LedgerLemmas

/-!
# Stage 1: holdings, balances and weights

The definitions the properties are stated in (`holdingView?`, `amountOf`,
`balance`, `balanceDelta`) and their generalisation to any weight over
(owner, instrument) (`weightOf`, `weightDelta`), which the proofs use so that
one analysis of the choice bodies serves balances and supply alike.
-/

namespace Stage1

open Daml Ledger

/-- `view` of the `Holding` interface, closed over its two implementations;
`none` for a contract that is not a holding.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L32-L33 -/
def holdingView? : TestToken → Option HoldingView
  | .token t => some t.holding                                       -- T:33
  | .tokenTransferOffer o => some (transferHoldingView o.transfer)  -- T:48-49
  | .tokenRules _ => none

/-- The amount of instrument `i` that contract `t` holds for `q`: its
holding view's amount if it is a holding owned by `q` for `i`, else zero.
Model: a contract's contribution to a balance -/
def amountOf (q : Party) (i : InstrumentId) (t : TestToken) : Decimal :=
  match holdingView? t with
  | some h => if h.owner = q ∧ h.instrumentId = i then h.amount else 0
  | none => 0

/-- `q`'s balance of instrument `i` in the ACS: the total amount of `q`'s
holdings for `i`, locked or not.
Model: balance, as wallets compute it over the `Holding` interface -/
def balance (q : Party) (i : InstrumentId) (s : State) : Decimal :=
  (s.active.map fun (_, t) => amountOf q i t).sum

/-- How a successful command changes `q`'s balance of `i`, from the ACS `s` it
runs in: by cases on the command and the choice.

* create: plus the created holding's amount;
* archive: minus the archived holding's amount;
* fetch: nothing;
* exercise: per choice, one clause each, as agreed
  (docs/stage1-ownership.md): what the choice creates minus what it consumes.

Model: the reviewed balance-change characterisation (docs/stage1-ownership.md) -/
def balanceDelta (s : State) (q : Party) (i : InstrumentId) : Cmd → Decimal
  | .create t => amountOf q i t
  | .archive cid _ =>
    match s.lookup cid with
    | some t => -amountOf q i t
    | none => 0
  | .fetch .. => 0
  | .exercise _ (.TransferFactory_PublicFetch ..) _ => 0
  | .exercise cid .TransferInstruction_Withdraw _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      amountOf q i (.token { holding := { transferHoldingView o.transfer with lock := none } })
        - amountOf q i (.tokenTransferOffer o)
    | _ => 0
  | .exercise cid .TransferInstruction_Reject _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      amountOf q i (.token { holding := { transferHoldingView o.transfer with lock := none } })
        - amountOf q i (.tokenTransferOffer o)
    | _ => 0
  | .exercise cid .TransferInstruction_Accept _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      amountOf q i (.token { holding := { transferHoldingView o.transfer with
          owner := o.transfer.receiver, lock := none } })
        - amountOf q i (.tokenTransferOffer o)
    | _ => 0
  | .exercise _ (.TransferInstruction_Update ..) _ => 0
  | .exercise _ (.TransferFactory_Transfer ..) _ => 0

/-! ### Weights: balances and supply as instances of one sum -/

/-- The amount a contract holds, counted when its holding view's owner and
instrument satisfy `P`; zero otherwise, and for non-holdings. A balance counts
one owner and one instrument; supply counts one instrument and every owner.
Model: generalisation of `amountOf`, for proofs shared by balance and supply -/
def weightOf (P : Party → InstrumentId → Bool) (t : TestToken) : Decimal :=
  match holdingView? t with
  | some h => if P h.owner h.instrumentId then h.amount else 0
  | none => 0

/-- `balanceDelta`, for any weight: what each command creates minus what it
consumes, counted by `weightOf P`.
Model: generalisation of `balanceDelta`, for proofs shared by balance and supply -/
def weightDelta (P : Party → InstrumentId → Bool) (s : State) : Cmd → Decimal
  | .create t => weightOf P t
  | .archive cid _ =>
    match s.lookup cid with
    | some t => -weightOf P t
    | none => 0
  | .fetch .. => 0
  | .exercise _ (.TransferFactory_PublicFetch ..) _ => 0
  | .exercise cid .TransferInstruction_Withdraw _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      weightOf P (.token { holding := { transferHoldingView o.transfer with lock := none } })
        - weightOf P (.tokenTransferOffer o)
    | _ => 0
  | .exercise cid .TransferInstruction_Reject _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      weightOf P (.token { holding := { transferHoldingView o.transfer with lock := none } })
        - weightOf P (.tokenTransferOffer o)
    | _ => 0
  | .exercise cid .TransferInstruction_Accept _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      weightOf P (.token { holding := { transferHoldingView o.transfer with
          owner := o.transfer.receiver, lock := none } })
        - weightOf P (.tokenTransferOffer o)
    | _ => 0
  | .exercise _ (.TransferInstruction_Update ..) _ => 0
  | .exercise _ (.TransferFactory_Transfer ..) _ => 0

/-- The predicate of a balance: owner `q`, instrument `i`.
Model: instance of `weightOf` -/
def ownedBy (q : Party) (i : InstrumentId) : Party → InstrumentId → Bool :=
  fun o j => decide (o = q ∧ j = i)

theorem amountOf_eq_weightOf (q : Party) (i : InstrumentId) :
    amountOf q i = weightOf (ownedBy q i) := by
  funext t; simp only [amountOf, weightOf, ownedBy, decide_eq_true_eq]

theorem balance_eq_weight (q : Party) (i : InstrumentId) (s : State) :
    balance q i s = s.sumBy (weightOf (ownedBy q i)) := by
  rw [← amountOf_eq_weightOf]; rfl

theorem balanceDelta_eq_weightDelta (q : Party) (i : InstrumentId) (s : State) (cmd : Cmd) :
    balanceDelta s q i cmd = weightDelta (ownedBy q i) s cmd := by
  cases cmd with
  | exercise cid ch actors =>
    cases ch <;> simp only [balanceDelta, weightDelta, amountOf_eq_weightOf]
  | _ => simp only [balanceDelta, weightDelta, amountOf_eq_weightOf]

theorem weightOf_of_view {t : TestToken} {v : HoldingView} (h : holdingView? t = some v)
    (P : Party → InstrumentId → Bool) :
    weightOf P t = if P v.owner v.instrumentId then v.amount else 0 := by
  simp [weightOf, h]


/-- The contract id behind a `HoldingCid`.
Model: projection of the closed `ContractId Holding` -/
def HoldingCid.contractId : HoldingCid → ContractId
  | .TokenCid cid => cid
  | .TokenTransferOfferCid cid => cid

end Stage1
