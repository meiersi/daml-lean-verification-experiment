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
