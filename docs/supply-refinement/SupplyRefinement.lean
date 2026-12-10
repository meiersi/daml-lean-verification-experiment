import VersoManual
import SpliceLean.Sidequest.SupplyModel

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Token registries refine the supply model" =>
%%%
authors := ["splice-lean agents"]
%%%

Informal proofs that three token registries refine the supply model: who can
change an instrument's total supply, and by how much. The model is formal
(`SpliceLean/Sidequest/SupplyModel.lean`); the proofs below are not. They are
meant to show which proofs go through as they stand, and where the model or
the code has to change first.

The code is Splice 0.10.2, as checked out in `_refs/splice` (paths below are
relative to it). `UA` abbreviates
`token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Allocations.daml`.

*Short answer.*

* *TestTokenV1* refines the model with `mint` and `burn` only, once its
  `Holding` interface is closed as in Stage 1. Upstream, a party can
  counterfeit an input holding and so raise supply alone.
* *TestTokenV2* refines the model for mint offers. Mint allocations need the
  executors, not the receiver, to count as the claimant. An iterated mint
  allocation grants an unbounded mint right, which the model cannot express.
* *Amulet* refines the model for every reward that is claimed by its owner,
  given one invariant about rounds. Four mechanisms do not fit yet: claims by
  a validator for its users, reassigning coupons, the development fund
  manager, and the DevNet faucet.

All the gaps have the same shape: *the admin hands part of its control to
someone else*. The last section proposes how the model could say so.

# The model

The state is the total `supply` and, per party, what the admin has approved
for that party to mint:

{docstring Sidequest.Supply.State}

{docstring Sidequest.Supply.Step}

Only `mint` and `claim` raise the supply. `mint` is the admin's, and `claim`
spends an approval that only the admin can give. So in every run, the supply
is at most what the admin minted plus what it approved.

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
* `mintable p` is the total of the *mint rights* that `p` can exercise: a
  contract that some choice consumes to create holdings out of nothing.

The proof is then always the same case split. Every choice that creates or
archives a holding or a mint right is one of: (a) a *move*, which keeps both
totals; (b) a model step, taken by a party allowed to take it. The
non-admin cases are the ones to check: they must be `claim`, `burn` or
`decline`, and a `claim` must spend no more than a right that was already
counted.

# TestTokenV1

`token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml`.

*Abstraction.* `supply` sums `Token`, `TokenTransferOffer` and
`TokenAllocation` amounts (the last two are the sender's locked holdings).
There are no mint rights: `mintable` is zero.

*Claim.* With the `Holding` interface closed, every commit is zero steps,
one `mint` by the admin, or one `burn`.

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
`SpliceLean/Stage1/Supply.lean`, without allocations): it is this theorem with
`mintable` fixed at zero.

*Gap: counterfeit inputs.* Upstream, `consumeHoldingAmount` fetches its
inputs through the `Holding` interface (L262) and checks only owner,
instrument and lock. A party can implement `Holding` in its own template,
sign a "holding" of any amount alone, and pass it as an input. The fake is
archived and real `Token`s are created with the admin's authority from
`TokenRules`: supply rises with no step by the admin. Stage 1 closes the
interface to rule this out. The code is a test token, but the pattern (trust
an interface view, then create real holdings) is worth checking for in
production registries.

# TestTokenV2

`token-standard/examples/splice-test-token-v2/`, with the V1-via-V2 defaults
from the token-standard utils.

*Abstraction.* `supply` sums `Token` amounts; offers and allocations are not
holdings, and their inputs stay locked `Token`s. The mint rights:

* a `TokenTransferOffer` with `mintAmount > 0`: `mintAmount`, for the
  receiver;
* a mint allocation (authorizer: the mint account) that the admin accepted:
  the total of its legs, for its executors (see below).

*Claim.* Without iterated mint allocations, every commit is zero or more
steps of the model.

*Proof.*

* A `Token` is signed by its account's parties and the admin. A root create
  or archive is a `mint` by the admin, or a `burn`.
* `TokenRules_OfferMint` (`TestTokenV2.daml`, L115-L158) is controlled by the
  admin and creates an offer with `mintAmount` set: `approve`. So is a root
  create of any offer with `mintAmount > 0`, since the admin signs offers.
* Accepting an offer (`TestTokenV2/Transfer.daml`, L189-L204) archives its
  locked inputs and creates the receiver's `Token`; supply rises by
  `max(amount − inputs, 0) ≤ mintAmount`. That is a `claim` of the increase
  and a `decline` of the rest, both by the receiver.
* Rejecting or withdrawing a mint offer always aborts (upstream bug B3,
  `docs/upstream-bugs.md`); the admin can still archive it directly:
  `withdraw`.
* Transfers, allocations of real accounts, unlocking, and expired locks are
  moves.
* Batch settlement (`SettlementFactory_SettleBatch`, `UA` L377-L400) checks
  that both sides of every leg are allocated (`UA` L420-L465). A leg from the
  mint account counts no debit (`UA` L180-L195), so supply rises by the mint
  legs: a `claim` by the executor, who submits the batch, against the mint
  allocation. Legs to the burn account are a `burn`.

*Gap: who claims a mint allocation.* The executors, not the receiver, decide
when a mint allocation is settled. The proof above therefore counts the right
for the executors. That reads oddly ("the executor may mint"), but it is
accurate: the admin accepted an allocation that lets the executors mint.

*Gap: iterated mint allocations.* An allocation with
`nextIterationFunding` may be settled again and again, and each settlement may
add extra legs of any positive amount (`validateNextIterationArgs`, `UA`
L400-L414; `settleTokenAllocationV2`, `TestTokenV2/Allocation.daml`
L336-L392). For the mint account that is an unbounded right to mint, granted
by the admin's acceptance. `mintable` is a number, so the model cannot
express it. Found by reading; not tested.

# Amulet

`daml/splice-amulet/daml/Splice/`, without `splice-dso-governance`. The admin
is the DSO party.

*Abstraction.* `supply` sums `Amulet` and `LockedAmulet` (`initialAmount`).
The mint rights are the inputs that `summarizeAndConsumeInputs`
(`AmuletRules.daml` L1391) turns into new Amulet. Each counts for the party it
is fetched for, the transfer's sender:

* round-based coupons for round `r` (`AppRewardCoupon`, `SvRewardCoupon`,
  `ValidatorLivenessActivityRecord`, `ValidatorFaucetCoupon`), at the rate of
  the `IssuingMiningRound` or `ClosedMiningRound` for `r`, *if one exists*,
  and zero before;
* `RewardCouponV2`, `UnclaimedActivityRecord` and `DevelopmentFundCoupon`, at
  their fixed amounts.

The pools `UnclaimedReward` and `UnclaimedDevelopmentFundCoupon` are not mint
rights: no choice in `splice-amulet` mints from them directly.

*Invariant (rounds).* While an `OpenMiningRound` for `r` exists, there is no
`IssuingMiningRound` or `ClosedMiningRound` for `r`. The `AmuletRules` round
choices keep it: rounds advance from open to summarizing to issuing to
closed, each step archiving the previous contract, and a new open round
takes the number after the latest one (L565). A root create by the DSO can break it; the proof then needs
the rate frozen at the first issuing round, or a step that is the DSO's.

*Claim.* Leaving out the four mechanisms listed as gaps below, every commit
is zero or more steps of the model.

*Proof.*

* *Transfers are claims plus a move.* `AmuletRules_Transfer` (L205) and the
  paths that reuse it (preapprovals, two-step transfers, the token-standard
  factories, governance locks) create exactly the inputs' amounts plus the
  coupons' values: fees are zero (L1609) and the change is the leftover
  (L1629-L1637). Each coupon is fetched for the sender as owner
  (`fetchAndArchive forOwner`), and round-based ones need the issuing round
  for their round: each is a `claim` by the sender of a right already
  counted.
* *Creating round-based coupons changes nothing.* Validators, users (a
  `ValidatorRewardCoupon` inside a burn) and featured apps create them while
  their round is open, so by the invariant they count zero.
* *Starting to issue a round is `approve`.* `AmuletRules_MiningRound_StartIssuing`
  (L587, controller DSO) creates the `IssuingMiningRound`: every coupon of the
  round becomes mintable at once. This is why `approve` takes a list.
* *Closing a round changes nothing*: the `ClosedMiningRound` carries the same
  rates (L636). Archiving it (L658, DSO) strands the round's remaining
  coupons: `withdraw`.
* *DSO-only steps.* Expiring coupons into `UnclaimedReward`
  (`AmuletRules_ClaimExpiredRewards`, L667, and V2) is `withdraw`.
  `ProcessRewardsV2_ProcessBatch` (`Amulet/RewardAccountingV2.daml` L75)
  creates `RewardCouponV2`s: `approve`. Converting activity markers into
  `AppRewardCoupon`s (L950, DSO) stamps them with an open round: they count
  zero, as above.
* *Burns.* Expiring dust (`Amulet_ExpireV2`, `Amulet.daml` L173;
  `LockedAmulet_ExpireAmuletV2`, L263) and `splitAndBurn'` (buying traffic,
  paying preapproval fees) archive Amulet without replacement: `burn`.
* *Declines.* `SvRewardCoupon_ArchiveAsBeneficiary` (L623) and
  `DevelopmentFundCoupon_Reject` (L671): `decline` by the beneficiary.
* Unlocking a `LockedAmulet`, and token-standard allocations, are moves. A
  settlement batch is balanced, apart from legs to the burn account (`burn`).
  Settling a single allocation outside a batch needs the DSO among the
  actors; whatever it creates beyond its inputs is a `mint` by the DSO.

*Gaps.* Four mechanisms are outside the model:

1. *Validators claim for their users.* A `ValidatorRewardCoupon` belongs to
   a user, and any validator holding a `ValidatorRight` signed by that user
   claims it (L1447-L1455). The claimant is not the owner of the right.
2. *Coupons can be reassigned.* `RewardCoupon_AssignBeneficiaries`
   (`Amulet.daml` L740) lets the provider split a `RewardCouponV2` among up to
   20 beneficiaries: mintable moves between parties, at no step of the
   admin's. With Decimal rounding each share is rounded separately, so the
   total can grow by up to 10⁻⁹ per coupon. That is real, tiny, and hidden by
   the mirror's exact rationals (D1).
3. *The development fund manager.* The manager configured in `AmuletRules`,
   not the DSO, turns the pool into `DevelopmentFundCoupon`s
   (`AmuletRules_AllocateDevelopmentFundCoupon`, L845), and can withdraw a
   beneficiary's coupon (`DevelopmentFundCoupon_Withdraw`, L662).
4. *DevNet.* With `isDevNet` set, `AmuletRules_DevNet_Tap` (L400) lets any
   receiver mint up to 10⁸ per transaction: unbounded rights for everybody.

# Proposed changes to the model

Each gap is a right the admin hands on. Four additions would cover all of
them while keeping "only the admin creates mint rights":

* *Assign* (gap 2, and the development fund): a party moves part of its own
  `mintable` to other parties; total `mintable` stays the same.
* *Delegate* (gaps 1 and 3, and mint allocations in TestTokenV2): a step for
  `p` may be taken by a party that `p` has authorized. For a validator, the
  user signed the authorization. For the fund manager, the DSO's
  configuration names it. The cleanest form may be to count the
  development-fund pool as the manager's `mintable`, and then use *assign*.
* *Unbounded approvals* (DevNet, iterated mint allocations): `mintable p`
  may be unbounded, and only the admin can grant that.
* *Rounding* (gap 2): whether the model should be exact, or allow
  rounding-sized increases by non-admin parties.

The questions to decide before any of this is formalized: which of these
belong in the model, and which should instead be reported as findings in the
code (counterfeit inputs in TestTokenV1, iterated mint allocations in
TestTokenV2, rounding in reassignment)?
