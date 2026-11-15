# Stage 2: the stripped-down `TestTokenV2` (REVIEW POINT)

2026-11-15. Step 2 of Stage 2 (EXPERIMENT.md): the Daml module for the V1
transfer path of `TestTokenV2`, with the authorization model replaced as
agreed, and the token's V1 transfer tests ported to it. Nothing is mirrored in
Lean yet.

Files, in `daml/stage2/daml/Splice/Testing/Tokens/`:

| File | Lines | What |
|---|---|---|
| `TestTokenV2.daml` | ~450 | the module; its header lists every source and every stripping decision |
| `TestTokenV2/TestTransferInstructionV1.daml` | ~310 | the ported tests |
| `TestTokenV2/Findings.daml` | ~70 | three findings, as passing tests |

## What the module contains

- **Templates.**
  - `Token`: a holding owned by an account, signed by the account's
    principal and the admin. Its `ensure` requires a positive amount and a
    regular account (one with an owner).
  - `TokenTransferOffer`: a transfer instruction in state Authorized. It is
    **not** a holding. The offered amount sits in a separate locked `Token`,
    listed in its `transfer.inputHoldingCids`.
  - `TokenRules`: the V1 factory (`TransferFactory_Transfer`,
    `TransferFactory_PublicFetch`) and `TokenRules_OfferMint`.
- **Choices on the offer:** V1's accept, reject, withdraw and update. Each has
  V1's controller and the body of the matching V2 transition.
- **Kept from the original:** the V2 helpers `debitHoldings`,
  `sumAndArchiveHoldings`, `createLockedInputs`, `unlockTokenTransferOffer`,
  `fetchAndArchiveLockedToken` and `fetchAndArchiveUnlockedToken`, as they
  are.

## The authorization replacement (as agreed)

"An account is controlled by its owner alone." The five transitions are kept,
as explicit code:

| Transition | Where |
|---|---|
| Init → Authorized (the sender accepts) | `transferFactory_transfer`: debit the unlocked inputs, lock the amount in a new token, create the offer |
| Authorized → Accepted (the receiver accepts) | `TransferInstruction_Accept`: archive the locked token, create the receiver's token |
| Authorized → Rejected / Withdrawn | `TransferInstruction_Reject` / `_Withdraw`: archive the locked token, return the amount unlocked |
| Init → Withdrawn | never reached: with owner-only accounts no offer is ever left in Init |
| Init → Accepted (transfer to oneself) | `transferFactory_transfer`, in one go |

With owner-only accounts every active offer is in state Authorized. So
`actionAuthorizers`, `availableActions` and `checkActors` reduce to constants
or always pass, and they are dropped. The module header gives the argument.

Also stripped:
- accounts' `provider` and `id`;
- allocations and the V2 choices;
- the event log, a non-consuming exercise that only checks the admin;
- metadata and choice contexts;
- the views.

## The ported tests

All 14 of `TestTransferInstructionV1` (V2 token) except one: the
account-id test, because account ids are stripped. They have the same names
and expected failures, including the original's error ids. The original's
wallet and registry calls became direct submissions, as in Stage 1. The
registry's choice context became an explicit disclosure of the locked token
to the receiver. Minting in the setup uses `TokenRules_OfferMint` plus an
accept, as the token's registry does.

## Findings: three upstream bugs, fixed here

The maintainer classified all three findings as bugs (2026-11-15). They are
written up for the Splice maintainers in
[upstream-bugs.md](upstream-bugs.md). The module fixes them (marked "FIX"),
and `Findings.daml` tests the fixed behaviour.

1. **B1.** Instructing now checks `executeBefore`. The ported
   `test_transfer_executeBefore` therefore fails with the deadline error
   rather than the offer's `ensure`, as noted in the test.
2. **B2.** After `executeBefore` the locked token is the sender's (its lock
   has expired). Accepting is refused; rejecting and withdrawing archive the
   instruction and leave the token alone. An instruction can no longer get
   stuck.
3. **B3.** Rejecting a mint offer creates no holding for the mint account.
   Withdrawing a mint offer is still controlled by the V1 stub party, so
   through V1 it can be accepted or rejected, not withdrawn.

## What this means for the escrow abstraction (preview, for step 3)

- **Pending is time-dependent.** Before `executeBefore`, a pending
  transfer's amount is locked. Afterwards it is the sender's again, without
  any step: the expired lock makes the token free. Then accept is refused,
  and reject or withdraw only remove the instruction (B2, fixed). The Stage 1
  escrow has no time. Here "free" has to count expired locks, and a pending
  transfer past its deadline holds nothing.
- **Pending without escrowed funds.** A mint offer is pending with no locked
  token behind it (`mintAmount`). In the escrow it looks like Stage 1's
  `mintOffer`, and accepting or rejecting it settles it (B3, fixed).
- **The offer and its funds are separate contracts.** The abstraction has to
  pair each offer with its locked token, via `inputHoldingCids`.

## Decisions requested

- Approve the stripped module, the replacement of the authorization model as
  written, and the ported tests.
- The three fixes (B1-B3) as implemented, and `docs/upstream-bugs.md`.
