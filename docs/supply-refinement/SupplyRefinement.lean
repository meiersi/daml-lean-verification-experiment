import VersoManual
import SpliceLean.Sidequest.SupplyModel

open Verso.Genre Manual

#doc (Manual) "Token registries refine the supply model" =>

Informal proofs that five token registries refine the supply model: who can
change an instrument's total supply, and by how much. The model is formal
(`SpliceLean/Sidequest/SupplyModel.lean`); the proofs below are not.

The code is Splice 0.10.2, as checked out in `_refs/splice` (paths below are
relative to it), except for Circle's stablecoin and the DA registry (see their chapters). `UA` abbreviates
`token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Allocations.daml`.

*Short answer.* Under the assumptions below, all five registries refine the
model: TestTokenV1 with `mint` and `burn` only, Circle's stablecoin and the
DA registry without `assign`, TestTokenV2 and Amulet with the whole model. The
proofs found three things to report upstream (last
section): rounding when coupons are reassigned, unbounded minting through
iterated mint allocations, and transfers to the DSO that are logged as burns
but stay spendable. A fourth, F4, is proposed: batch settlement runs any
allocation implementation with the admin's authority.

# Assumptions

* *A1. Closed vetting.* Only the registry's own packages, and the standard's,
  are vetted, so every contract that implements `Holding` is one of the
  registry's holdings. Without it, TestTokenV1 accepts counterfeit inputs
  (see there), and batch settlement in TestTokenV2, Amulet and the DA
  registry hands the admin's authority to any allocation (F4). In Canton,
  the participants hosting the admin must have vetted every package whose
  code runs with the admin's authority, so A1 holds as long as the admin's
  participants vet only the registry's and the standard's packages.
  `docs/upstream-bugs.md` has a TODO to remove this assumption.
* *A2. No iterated mint allocations* (TestTokenV2). They are unbounded mint
  rights; finding F2 proposes to forbid them.
* *A3. Not DevNet* (Amulet): `isDevNet` is false, so the faucet
  (`AmuletRules_DevNet_Tap`, `AmuletRules.daml` L400) is closed.
* *A4. Validator rights are for oneself* (Amulet): every `ValidatorRight` has
  `user = validator`. Validator rewards stem from traffic purchases, which a
  party makes for itself.
* *A5. The development fund manager acts for the DSO* (Amulet): the manager named in the DSO's `AmuletRules` configuration
  counts as the admin when it allocates or withdraws development fund coupons.
  The pool it allocates from is the DSO's.
* *A6. Circle's role holders act for the admin* (Circle): the owner, the
  master minter and the minter controllers recorded in
  `CircleStablecoinState` count as the admin, and only they can produce
  signatures with their registered keys. Relayers only carry signed intents.
  This is the stablecoin's design: a minter controller may raise its minter's
  allowance without bound, so the admin's control of supply is Circle's
  control of these keys.

# The model

The state is the total `supply` and, per party, what that party may mint:

{docstring Supply.State}

{docstring Supply.Step}

Only `mint` and `claim` raise the supply. `mint` is the admin's. `claim`
spends a mint right that only the admin can create (`approve`); others can
only pass rights on (`assign`) or give them up (`decline`). So in every run,
the supply is at most what the admin minted plus what it approved.

# What refinement means here

A registry refines the model when there is an *abstraction* `α`, from the
active contracts of a ledger to a model state, such that for every commit on
a reachable ledger, from `s` to `s'`:

* `α s'` follows from `α s` by *zero or more* model steps;
* each step is taken by a party that acts in the commit: the requester
  (DEVIATIONS.md, D9: one requester per commit). Upstream, a submission can
  act as several parties; then each step is taken by one of them.

Zero steps is the common case: every transfer, offer, lock and unlock
leaves `α` unchanged. Reachable ledgers are the open world of EXPERIMENT.md:
any parties, honest or not, may submit anything the ledger's authorization
rules allow. In particular the admin may create or archive its contracts
directly (*root* actions), not only through the registry's choices.

`α` always has the same shape:

* `supply` is the total amount of all holdings of the instrument.
* `mintable p` is the total of the *mint rights* that `p` can exercise:
  contracts that some choice consumes to create holdings out of nothing.

The proof is always the same case split. Every choice that creates or
archives a holding or a mint right is either a *move*, which keeps both
totals, or a model step taken by a party allowed to take it. The cases to
check are the non-admin ones: they must be `claim`, `burn`, `decline` or
`assign`, and a `claim` must spend no more than a right already counted.

# TestTokenV1

`token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml`.

*Abstraction.* `supply` sums `Token`, `TokenTransferOffer` and
`TokenAllocation` amounts (the last two are the sender's locked holdings).
There are no mint rights: `mintable` is zero.

*Claim.* Under A1, every commit is zero steps, one `mint` by the admin, or
one `burn`.

*Proof.*

* Every holding is signed by the admin and its owner (or sender), so a root
  create needs the admin: a `mint` by the admin. A root archive is a `burn`,
  which anybody may take.
* Every choice is a move. The transfer and allocation factories archive
  inputs worth at least the amount and create the amount plus the change
  (`consumeHoldingAmount`, L259-L280). Accepting, rejecting or withdrawing an
  offer, and executing, cancelling or withdrawing an allocation, archive one
  holding and create one of the same amount.

The Lean mirror proves this for Stage 1 (`Stage1.total_supply` in
`SpliceLean/Stage1/Supply.lean`, without allocations), where the interface is
closed by construction.

*Why A1.* `consumeHoldingAmount` fetches its inputs through the `Holding`
interface (L262) and checks only owner, instrument and lock. Without A1, a
party implements `Holding` in its own template, signs a "holding" of any
amount alone, and passes it as an input. The fake is archived and real
`Token`s are created with the admin's authority from `TokenRules`: supply
rises with no step by the admin.

# TestTokenV2

`token-standard/examples/splice-test-token-v2/`, with the V1-via-V2 defaults
from the token-standard utils.

*Abstraction.* `supply` sums `Token` amounts; offers and allocations are not
holdings, and their inputs stay locked `Token`s. The mint rights:

* a `TokenTransferOffer` with `mintAmount > 0`: `mintAmount`, for the
  receiver;
* a mint allocation (authorizer: the mint account) that the admin accepted:
  the total of its legs, for its executors. The executors decide when it is
  settled, so the right is theirs.

*Claim.* Under A2, every commit is zero or more steps of the model.

*Proof.*

* A `Token` is signed by its account's parties and the admin. A root create
  or archive is a `mint` by the admin, or a `burn`.
* `TokenRules_OfferMint` (`TestTokenV2.daml`, L115-L158) is controlled by the
  admin and creates an offer with `mintAmount` set: `approve`. So is a root
  create of any offer with `mintAmount > 0`, since the admin signs offers.
  Accepting a mint allocation from the mint account is the admin's too:
  `approve`, for the executors.
* Accepting an offer (`TestTokenV2/Transfer.daml`, L189-L204) archives its
  locked inputs and creates the receiver's `Token`; supply rises by
  `max(amount − inputs, 0) ≤ mintAmount`. That is a `claim` of the increase
  and a `decline` of the rest, both by the receiver.
* Rejecting or withdrawing a mint offer always aborts (upstream bug B3); the
  admin can still archive it directly: `withdraw`.
* Transfers, allocations of real accounts, unlocking, and expired locks are
  moves.
* Batch settlement (`SettlementFactory_SettleBatch`, `UA` L377-L400) checks
  that both sides of every leg are allocated (`UA` L420-L465). A leg from the
  mint account counts no debit (`UA` L180-L195), so supply rises by the mint
  legs: a `claim` by the executor that submits the batch. Without A2 the legs
  are not bounded (finding F2). Legs to the burn account are a `burn`.
  Cancelling a mint allocation (executors) is a `decline`.

# Amulet

`daml/splice-amulet/daml/Splice/`, without `splice-dso-governance`. The admin
is the DSO party.

*Abstraction.* `supply` sums `Amulet` and `LockedAmulet` (`initialAmount`).
The mint rights are the inputs that `summarizeAndConsumeInputs`
(`AmuletRules.daml` L1391) turns into new Amulet. Each counts for the party
that may claim it, which is its owner (for a `ValidatorRewardCoupon`, by A4):

* round-based coupons for round `r` (`AppRewardCoupon`, `SvRewardCoupon`,
  `ValidatorRewardCoupon`, `ValidatorLivenessActivityRecord`,
  `ValidatorFaucetCoupon`), at the rate of the `IssuingMiningRound` or
  `ClosedMiningRound` for `r`, *if one exists*, and zero before;
* `RewardCouponV2`, `UnclaimedActivityRecord` and `DevelopmentFundCoupon`, at
  their fixed amounts.

The pools `UnclaimedReward` and `UnclaimedDevelopmentFundCoupon` are not mint
rights: only the DSO (by A5, including the fund manager) turns them into
coupons.

*Invariant (rounds).* While an `OpenMiningRound` for `r` exists, there is no
`IssuingMiningRound` or `ClosedMiningRound` for `r`. The `AmuletRules` round
choices keep it: rounds advance from open to summarizing to issuing to
closed, each step archiving the previous contract, and a new open round
takes the number after the latest one (L565). A root create by the DSO can
break it; the proof then needs the rate frozen at the first issuing round.

*Claim.* Under A3 to A5, every commit is zero or more steps of the model.

*Proof.*

* *Transfers are claims plus a move.* `AmuletRules_Transfer` (L205) and the
  paths that reuse it (preapprovals, two-step transfers, the token-standard
  factories, governance locks) create exactly the inputs' amounts plus the
  coupons' values: fees are zero (L1609) and the change is the leftover
  (L1629-L1637). Each coupon is fetched for the sender as owner, or, for a
  `ValidatorRewardCoupon`, through a `ValidatorRight` that by A4 is the
  sender's own (L1447-L1455). Round-based coupons need the issuing round for
  their round. So each is a `claim` by the sender of a right already counted.
* *Creating round-based coupons changes nothing.* Validators, users (a
  `ValidatorRewardCoupon` inside a burn) and the DSO (converting activity
  markers, L950) create them while their round is open, so by the invariant
  they count zero.
* *Starting to issue a round is `approve`.* `AmuletRules_MiningRound_StartIssuing`
  (L587, controller DSO) creates the `IssuingMiningRound`: every coupon of the
  round becomes mintable at once. This is why `approve` takes a list.
* *Closing a round changes nothing*: the `ClosedMiningRound` carries the same
  rates (L636). Archiving it (L658, DSO) strands the round's remaining
  coupons: `withdraw`.
* *Other DSO steps.* Expiring coupons into `UnclaimedReward`
  (`AmuletRules_ClaimExpiredRewards`, L667, and V2) is `withdraw`.
  `ProcessRewardsV2_ProcessBatch` (`Amulet/RewardAccountingV2.daml` L75)
  creates `RewardCouponV2`s: `approve`.
* *The development fund* (A5). Allocating a coupon from the pool
  (`AmuletRules_AllocateDevelopmentFundCoupon`, L845) is `approve`; the
  manager withdrawing it (`DevelopmentFundCoupon_Withdraw`, `Amulet.daml`
  L662) and the DSO expiring it (L680) are `withdraw`.
* *Assignments.* `RewardCoupon_AssignBeneficiaries` (`Amulet.daml` L740,
  controller the provider) splits the provider's `RewardCouponV2`s among
  beneficiaries: one `assign` by the provider per beneficiary, exactly so with
  exact arithmetic; with Daml's rounding, see finding F1.
* *Burns.* Expiring dust (`Amulet_ExpireV2`, `Amulet.daml` L173;
  `LockedAmulet_ExpireAmuletV2`, L263) and `splitAndBurn'` (buying traffic,
  paying preapproval fees) archive Amulet without replacement: `burn`.
* *Declines.* `SvRewardCoupon_ArchiveAsBeneficiary` (L623) and
  `DevelopmentFundCoupon_Reject` (L671): `decline` by the beneficiary.
* Unlocking a `LockedAmulet`, and token-standard allocations, are moves. A
  settlement batch is balanced, apart from legs to the burn account (`burn`).
  Settling a single allocation outside a batch needs the DSO among the
  actors; whatever it creates beyond its inputs is a `mint` by the DSO.

# Circle's stablecoin

`circlefin/stablecoin-canton` at `6a5ed81` (in `repos/stablecoin-canton`, not
yet a reference checkout). Paths are relative to
`circle-stablecoin/daml/Circle/Stablecoin/`. The admin is
`instrumentId.admin`. Batch settlement uses the vendored
`splice-token-standard-utils-2.0.0.dar`, whose `UA` code is the same as
Splice 0.10.2's, line numbers included.

*Abstraction.* `supply` sums `CircleStablecoinHolding` amounts, locked or not
(`Holding.daml` L41-L51). The mint rights are minter allowances:
`mintable p` is the `allowance` of the `CircleStablecoinMinterState` for `p`
(`Instrument/MinterState.daml` L83-L95) if `p` is in the `enabledMinters` of
the `CircleStablecoinState` (`State.daml` L159-L178), and zero otherwise. If
the admin has created several minter states for `p`, take their sum.

The on-ledger `CircleStablecoinTotalSupply` counter is not part of `α`. The
registry's own paths keep it equal to `supply`; the admin's root actions and
a direct `Preapproval_Mint` (below) bypass it, as Circle documents
(`Holding/Preapproval.daml` L99-L108).

*Claim.* Under A6, every commit is zero or more steps of the model. A1 is not
needed: every path fetches its inputs as `CircleStablecoinHolding`, not
through the `Holding` interface (`Transfer/Settlement.daml` L42-L63,
`Transfer/Factory.daml` L288, `Allocation/Dispatch.daml` L99-L104).

*Proof.*

* *Root actions are the admin's.* A holding is signed by the admin and its
  owner, who is never the admin (`Holding.daml` L48-L51): a root create is a
  `mint` by the admin, a root archive a `burn`. Minter and issuer states are
  signed by the admin alone, so root creates and archives of them are
  `approve` or `withdraw` by the admin.
* *Allowances change through signed intents.*
  `CircleStablecoinState_ExerciseChoiceFromIntent` (`State.daml` L345-L392)
  is controlled by an allowed relayer, but acts only on an intent signed with
  the keys registered for its actor, who must hold the matching role
  (`isAuthorizedIntentActor`, L404). By A6 the actor is the admin:
  * `applyConfigureMinter` (L836) enables the minter or sets its allowance:
    `approve` or `withdraw` by the difference;
  * `applyIncrementMinterAllowance` (L880): `approve`;
  * `applyRemoveMinter` (L921) removes the minter and archives its state:
    `withdraw` of all of it;
  * the other intents (roles, keys, controllers, pause, blocklist, metadata,
    monitors, relayers) leave both totals unchanged.
* *Minting is a claim.* `mint` (`Transfer/Factory.daml` L219-L255), reached
  through `TransferFactory_Transfer` from the mint account, or through
  `CircleMintFactory_Mint` (`Transfer/MintFactory.daml` L66-L102), is
  controlled by the minter alone. It needs the minter enabled and its
  allowance at least the amount, decrements the allowance by the amount, and
  creates a holding of the amount through the recipient's preapproval
  (`Holding/Preapproval.daml` L109-L147). So it is a `claim` by the minter of
  a right already counted.
* *Direct mints are the admin's.* `Preapproval_Mint` exercised directly
  (controllers admin and minter) creates a holding without touching the
  allowance: a `mint` by the admin.
* *Burning is a burn.* `burn` (`Transfer/Factory.daml` L258-L329), reached
  through a transfer to the burn account or `CircleMintFactory_Burn`, lets an
  enabled minter archive its own holdings and get back the change: a `burn`
  by the minter. The allowance is not refunded.
* *Transfers are moves.* Splits (L125-L176), direct and preapproved transfers
  (`Transfer/Settlement.daml` L71-L104), locking for a two-step transfer
  (`Transfer/Factory.daml` L415-L439), and accepting, rejecting or
  withdrawing the instruction (`Transfer/Instruction.daml` L202-L308) archive
  inputs worth at least the amount and create the amount plus the change, or
  unlock a holding as it was. The V1 transfer API goes through the same V2
  code (`transferFactoryV1_transferDefaultImplUsingV2`).
* *Allocations are moves.* Allocations involving the mint or burn account
  are refused (`Allocation/Factory.daml` L237-L244), and the template only
  admits basic accounts (`Allocation.daml` L144-L151). Allocating locks the
  inputs (`Allocation/Dispatch.daml` L136-L185); cancelling and withdrawing
  unlock them (`Allocation.daml` L391-L459). Settling an allocation
  (`settleAllocationCore`, L193) creates the locked amount plus its net
  credit: within a batch (`Allocation/Factory.daml` L366, then `UA`
  L377-L400) every leg is allocated on both sides (`UA` L420-L465) and all
  legs are for this instrument, so the credits cancel. Settling outside a
  batch needs the admin among the actors; whatever it creates beyond its
  inputs is a `mint` by the admin. Iterated settlement is allowed but, with
  no mint account, it is a move too: B5 does not apply. The V1 allocation
  API wraps the same code (`CircleStablecoinAllocationV1`, L124).

Two things the code itself flags are harmless for the model, because both
need the admin. A minter state created outside the intent flow can be
duplicated by `applyConfigureMinter` (`State.daml` L818-L835). And the
`TotalSupply` counter drifts from `supply` exactly by the admin's direct
mints and root actions.

# The DA registry

`DACH-NY/canton-network-apps` at `4b0ba44` (in `repos/da-registry`, not a
reference checkout). Paths are relative to `app/registry/daml/registry/`:
`H/` is `utility-registry-holding-v0/src/main/daml/Utility/Registry/Holding/V0`,
`R/` is `utility-registry-v0/src/main/daml/Utility/Registry/V0` and `A/` is
`utility-registry-app-v0/src/main/daml/Utility/Registry/App/V0`. The admin is
the instrument's `registrar` (`H/Holding.daml` L62). Every registry contract
that can create holdings is also signed by a `provider`; the provider never
acts without the registrar, so it needs no assumption. Batch settlement uses
`splice-token-standard-utils-2.0.0.dar`, as Circle's does.

*Abstraction.* `supply` sums `Holding` amounts for the instrument, locked or
not (`H/Holding.daml` L24-L56). The mint rights:

* a `MintOffer` (`A/Model/Mint.daml` L120-L170): `mint.amount`, for
  `mint.holder`;
* a V2 allocation from the mint account: the total of its legs, for its
  executors, as in TestTokenV2.

*Claim.* Under A1, every commit is zero or more steps of the model.

*Proof.*

* *Root actions are the admin's.* A holding is signed by the registrar, its
  owner and its lockers (`H/Holding.daml` L47): a root create is a `mint` by
  the admin, a root archive a `burn`. Mint offers are signed by the provider
  and the registrar (L129): a root create is `approve`, a root archive
  `withdraw`.
* *Offering a mint is `approve`.* `AllocationFactory_OfferMint`
  (`A/Service/AllocationFactory.daml` L665-L715) is the registrar's.
* *Accepting a mint offer is a `claim`.* `MintOffer_Accept` (L134-L148) is
  the holder's; it consumes the offer and creates one holding of exactly
  `mint.amount` (`acceptMint`, L265-L310). Rejecting it (L150) is a
  `decline` by the holder, cancelling it (L162) a `withdraw` by the
  registrar.
* *Mint requests.* A holder's `MintRequest` is not a right: only the
  registrar can accept it (`MintRequest_Accept`, L60-L73), which is a `mint`
  by the admin.
* *Burns.* `BurnRequest_Accept` (`A/Model/Burn.daml` L65-L91, registrar) and
  `BurnOffer_Accept` (L184-L215, holder) archive the holder's inputs and
  return the change: a `burn` by the actor.
* *Holding choices are moves.* Split and merge (`H/Holding.daml` L190-L251,
  registrar, or the operator through the registrar service), unlock (L152,
  the lockers) and force transfer (L74-L137, registrar, to itself) keep the
  amount. Locking and the old transfer choices are disabled, as are all
  choices in `R/Holding/{Mint,Burn,Lock,Unlock,ForceTransfer}.daml`.
* *Transfers are moves.* Every V1 path goes through `collapseAction`
  (`H/Util.daml` L71-L242). It fetches inputs as `Holding`, requires
  `0 < output ≤ input` (L133), creates the output and the remainder, and
  archives all inputs (L241). This covers direct, two-step and preapproved
  transfers, V1 allocations, and the locks and unlocks of offers and
  requests (`R/Rule/Transfer.daml` L49-L124).
* *V2 allocations.* Allocating locks the inputs (a move) and needs the
  account's principal (`A/Service/AllocationFactory.daml` L193). For the mint
  account that is the registrar, so creating a mint allocation is
  `approve`. A mint allocation takes no inputs, does not iterate, and has
  only sender legs; a burn allocation does not iterate and has only receiver
  legs (`R/Holding/TokenApiUtilsV2.daml` L109-L207). Settling an allocation
  (`settleAllocationV2`, `R/Rule/Transfer.daml` L495-L604) burns its locked
  inputs and creates them again plus its net credit (`UA` L180-L195).
  * In a batch (`A/Service/AllocationFactory.daml` L316, then `UA`
    L377-L465), both sides of every leg are allocated, so the credits cancel
    except on mint and burn legs. A mint leg is a `claim` by the executor
    that submits the batch, bounded by the mint allocation, which settling
    consumes. A burn leg is a `burn`.
  * Withdrawing an allocation (`R/Holding/AllocationV2.daml` L64, the
    principal) unlocks it; for a mint allocation that is a `withdraw` by the
    registrar. Cancelling it (L80) by the executors is a `decline`.
  * Settling outside a batch needs the admin among the actors (L96), and so
    does `TransferRule_SettleAllocationV2` (`R/Rule/Transfer.daml` L169):
    what they create beyond their inputs is a `mint` by the admin.
* *Burn and mint at once.* `AllocationFactory_InternalBurnMint` (L370,
  provider and registrar) burns and creates any amounts: `burn` and `mint`
  by the admin.

*Why A1.* `collapseAction` and the allocation paths fetch inputs as
`Holding`, so counterfeit holdings are rejected. Batch settlement is not
protected that way: it exercises `Allocation_Settle`, which is
`controller actors`, with `actors = admin :: executors`, and the factory
supplies the registrar's authority. Without A1, an executor could include an
allocation of its own template whose `settle` creates a `Holding` owned by
the executor, signed by the registrar and the executor. See F4.

# Findings to report

F1, F2 and F3 are listed in `docs/upstream-bugs.md` as B4, B5 and B6. The
proof for Circle's stablecoin found nothing new to report. F4 is proposed.

* *F1. Rounding inflates reassigned coupons* (Amulet).
  `RewardCoupon_AssignBeneficiaries` computes each share as
  `amount * percentage`, which Daml rounds half to even at 10 decimals
  (`daml-lf-2.rst`, `MUL_NUMERIC`). A coupon of 3·10⁻¹⁰ split 50/50 becomes
  two coupons of 2·10⁻¹⁰: 4·10⁻¹⁰ in total. So the provider, not the DSO,
  raises what can be minted, by at most half a unit per share: at most 10⁻⁹
  per coupon with 20 beneficiaries. Small, but not under the DSO's control.
  Fix: give the last beneficiary the remainder.
* *F2. Iterated mint allocations are unbounded mint rights* (TestTokenV2,
  and the token-standard utils). An allocation with `nextIterationFunding`
  may be settled again and again, and each settlement may add extra legs of
  any positive amount (`validateNextIterationArgs`, `UA` L400-L414). For the
  mint account, that lets the executors mint any amount, as often as they
  like, once the admin has accepted a single allocation. Proposal: forbid
  iterated settlement for the mint account. Found by reading; not tested.
* *F3. Transfers to the DSO are logged as burns but stay spendable* (Amulet).
  An output to the DSO party is reported as a burn
  in the transfer events (`AmuletRules.daml` L1721), but the transfer still
  creates a live `Amulet` owned by the DSO (L1706-L1714), which the DSO can
  spend later. Supply computed from the event log then differs from supply on
  the ledger, unless the caller archives it. Such an output needs the DSO's
  authority (the receiver is a controller, `transferControllers`, L1077), and
  today's callers with that authority archive it in the same transaction
  (`Ans.daml` L123, L162). So the log is right by the callers' convention, not
  by the choice. For the model this is harmless: the archive is a burn by the
  DSO. Proposal: burn such outputs in the choice itself, or document the
  convention.
* *F4. Batch settlement hands the admin's authority to any allocation*
  (TestTokenV2, Amulet, the DA registry; proposed, not yet agreed).
  `settlementFactoryV2_settleBatchDefaultImpl` (`UA` L377-L400) exercises
  `Allocation_Settle` (`controller actors`) on each allocation the executors
  list, with the admin among the actors, from a factory the admin signs. Only
  the view's `admin` and settlement are checked (`UA` L434-L435), not the
  template. So the code of any `Allocation` implementation runs with the
  admin's authority, and could create holdings. Under A1 that code is the
  registry's own, and in Canton the admin's participants must have vetted
  it. Circle's factory checks the template (`Allocation/Factory.daml`
  L366-L381); the others should too, or the utils should do it.
