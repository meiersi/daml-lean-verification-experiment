# Bugs to report to the Splice maintainers

Bugs in Splice found by this experiment, collected here to report upstream.
The maintainer confirms each one before it is listed. All references are to
Splice 0.10.2 (`e214318`), relative to `token-standard/`.

Each bug is fixed in this repository's stripped-down Stage 2 module
(`daml/stage2/.../TestTokenV2.daml`, marked "FIX"), and a Daml Script test
checks the fixed behaviour (`daml/stage2/.../TestTokenV2/Findings.daml`).
Those tests run against the stripped module, not against the original
packages. A report upstream should come with a reproduction against the
original, using the token's own test environment
(`examples/splice-test-token-v2-test/`).

## B1. TestTokenV2: instructing a transfer does not check `executeBefore`

- **Where.** `examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2.daml`
  L168-L187, `token_transferFactory_transferImpl`. It checks
  `transfer.requestedAt` (L176) but not `transfer.executeBefore`.
  `TestTokenV1` checks both
  (`examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml`
  L178, `assertWithinDeadline "Transfer.executeBefore"`).
- **What happens.** A transfer whose `executeBefore` has already passed is
  instructed, provided `requestedAt <= executeBefore` (the offer's `ensure`).
  The amount is locked in a token whose lock has expired from the start.
- **Expected** (maintainer, 2026-11-15): "the missing check on
  executeBefore is a mistake". Instructing after `executeBefore` fails.
- **Suggested fix.** `assertWithinDeadline "transfer.executeBefore"
  transfer.executeBefore` after the `requestedAt` check.
- **Test.** `test_fix_B1_instructAfterExecuteBefore`.

## B2. TestTokenV2: after `executeBefore`, settling an instruction touches the locked token

- **Where.** `examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml`:
  - the transitions Authorized → Withdrawn (L132), Authorized → Rejected
    (L139) and Authorized → Accepted (L189);
  - `unlockTokenTransferOffer` (L298);
  - with `Holding.daml` L38 (`fetchAndArchiveLockedToken`) and L47
    (`fetchAndArchiveUnlockedToken`).
- **What happens.**
  - Instructing locks the amount in a token whose lock expires at
    `executeBefore`.
  - After that, `fetchAndArchiveUnlockedToken` accepts the token as an
    ordinary input: its lock has expired, and wallets count it as unlocked.
  - But accept, reject and withdraw all still archive the locked token
    (`fetchAndArchiveLockedToken`). So:
    - accepting **after the deadline** still succeeds, as long as the sender
      has not spent the token;
    - once the sender has spent it, the instruction is **stuck**: it stays
      active, and accept, reject and withdraw all fail, because the token
      they archive is gone.
- **Expected** (maintainer, 2026-11-15): "after expiry the locked token
  should not be touched. Accept is disallowed, but reject and withdraw should
  work and leave the token alone."
- **Suggested fix.**
  - Accept: `assertWithinDeadline "transfer.executeBefore"` first.
  - Reject and withdraw: unlock as now before `executeBefore`; from
    `executeBefore` on, archive the instruction only. The token's lock has
    expired, so it is already the sender's to spend.
- **Tests.** `test_fix_B2_noAcceptAfterExpiry`,
  `test_fix_B2_rejectAfterLockSpent`, `test_fix_B2_withdrawAfterExpiry`.

## B3. TestTokenV2: a mint offer cannot be rejected

- **Where.** `examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Transfer.daml`
  L139 (Authorized → Rejected) and L298 (`unlockTokenTransferOffer`), with
  `Holding.daml` L20-L29 (`Token`'s `ensure`: `isSome holding.account.owner`).
  The offer is created by `TokenRules_OfferMint`
  (`TestTokenV2.daml` L115).
- **What happens.** The sender of a mint offer is the mint account, which has
  no owner. Rejecting returns the amount to the sender by creating a token
  for the mint account, which `Token`'s `ensure` forbids, so the reject
  fails. A mint offer can only be accepted. (Its V1 withdraw controller is
  `specialAccountOwnerStubV1`, so it cannot be withdrawn through V1
  either.)
- **Expected** (maintainer, 2026-11-15): "mint offers should be rejected.
  there the offer code should avoid creating a holding and thus not trigger
  the ensures clause."
- **Suggested fix.** In `unlockTokenTransferOffer`, create no holding when
  the sender is a special account (`owner = None`).
- **Test.** `test_fix_B3_mintOfferRejected`.

## B4. Amulet: reassigning a reward coupon can inflate it by rounding

Found by the supply sidequest (`docs/supply-refinement/`, finding F1). Unlike
B1 to B3, it is outside `token-standard/`, and it is not reproduced in Daml
yet.

- **Where.** `daml/splice-amulet/daml/Splice/Amulet.daml` (relative to the
  Splice root) L740-L772, `rewardCouponV2_assignBeneficiariesImpl`: each
  beneficiary's coupon gets `c.amount * newBeneficiary.percentage`.
- **What happens.** Daml rounds the product half to even at 10 decimals
  (`_refs/canton/community/daml-lf/spec/daml-lf-2.rst`, `MUL_NUMERIC`). The
  shares need not add up to the original: a coupon of `0.0000000003` split
  50/50 becomes two coupons of `0.0000000002`. The provider, not the DSO,
  raises what can be minted, by at most half a unit (`5e-11`) per share, so at
  most `1e-9` per coupon with 20 beneficiaries.
- **Expected** (maintainer, 2026-12-10): to be reported.
- **Suggested fix.** Give the last beneficiary the remainder,
  `c.amount - sum of the other shares`, so the shares add up exactly.

## B5. Token-standard utils: an iterated mint allocation is an unbounded mint right

Found by the supply sidequest (finding F2), by reading only; not tested.

- **Where.** `splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Allocations.daml`
  L400-L414 (`validateNextIterationArgs`: extra legs need only a positive
  amount) and L180-L195 (`netAllocationCreditAmounts`: a mint account's
  sender legs count no debit); used by TestTokenV2's
  `settleTokenAllocationV2`
  (`examples/splice-test-token-v2/daml/Splice/Testing/Tokens/TestTokenV2/Allocation.daml`
  L336-L392).
- **What happens.** Once the admin accepts one allocation from the mint
  account with `nextIterationFunding` set, its executors can settle it again
  and again, each time adding extra mint legs of any amount.
- **Expected** (maintainer, 2026-12-10): iterated settlement should be
  forbidden for mint allocations.
- **Suggested fix.** Reject `nextIterationFunding` on allocations whose
  authorizer is the mint account (and likewise extra legs on them).

## B6. Amulet: a transfer to the DSO is logged as a burn but creates an Amulet

Found by the supply sidequest (finding F3), by reading only; low severity.

- **Where.** `splice-amulet/daml/Splice/AmuletRules.daml` L1706-L1714 (each
  output, including one owned by the DSO, creates an `Amulet`) and L1721
  (an output to the DSO is logged against `burnAccount`).
- **What happens.** The event log reports a burn, while the ledger holds a
  live Amulet owned by the DSO. Outputs to the DSO need its authority (the
  receiver is a controller, L1077), and today's callers with that authority
  archive the Amulet in the same transaction (`splice-amulet-name-service/daml/Splice/Ans.daml`
  L123, L162). So the log is right by the callers' convention only.
- **Expected** (maintainer, 2026-12-10): mostly agreed; the callers happen to
  archive the Amulet.
- **Suggested fix.** Archive (or do not create) outputs to the DSO inside the
  transfer, or document that callers must archive them.

## TODO: drop the closed-vetting assumption

The supply proofs assume closed vetting (assumption A1 in
`docs/supply-refinement/`): every contract implementing `Holding` is the
registry's own. TestTokenV1 needs it: `consumeHoldingAmount`
(`examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml`
L259-L280) fetches inputs through the `Holding` interface and checks only
owner, instrument and lock, so a party could pass a holding of its own
template, signed by itself alone, and get real `Token`s for it. To drop the
assumption, registries should fetch inputs as their own template (as
TestTokenV2 does), or check the template id. Amulet's token-standard
paths have a related pattern, found by the supply sidequest (proposed finding
F4): batch settlement (`settlementFactoryV2_settleBatchDefaultImpl`, used by
Amulet's `ExternalPartyAmuletRules` L181, TestTokenV2's `TokenRules` L79 and
the DA registry's `AllocationFactory` L316) exercises `Allocation_Settle` on
any allocation the executors list, with the admin's authority, without
checking its template. Circle's stablecoin checks it. In Canton the admin's
participants must vet the allocation's package, so this rests on their
vetting.
