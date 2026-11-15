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

## Findings (each a passing test in `Findings.daml`)

1. **Instructing after the deadline.** The V2 factory checks `requestedAt`
   but, unlike TestTokenV1, not `executeBefore`. A transfer whose deadline
   has already passed is instructed, and its lock has expired from the
   start.
2. **Spending an expired lock leaves the offer stuck.** Once `executeBefore`
   has passed, the sender can spend the locked token as an ordinary input,
   because `fetchAndArchiveUnlockedToken` accepts expired locks. The offer
   stays active, but accept, reject and withdraw now all fail: each of them
   archives the locked token, which is gone. The offer can never be
   settled.
3. **A mint offer cannot be rejected.** Rejecting returns the amount to the
   sender, which here is the mint account. `Token`'s `ensure` forbids a token
   in that account, so the reject fails. Withdrawing is controlled by the V1
   stub party, so a mint offer can only be accepted.

## What this means for the escrow abstraction (preview, for step 3)

- **Pending is time-dependent.** Before `executeBefore`, a pending transfer's
  amount is locked. Afterwards the sender can take it back unilaterally, by
  spending it, and the offer becomes unsettleable (finding 2). The Stage 1
  escrow has no time. Here "free" probably has to count expired locks, and
  "pending" may need an "expired" variant.
- **Pending without escrowed funds.** A mint offer is pending with no locked
  token behind it (`mintAmount`): in the escrow it would look like
  `mintOffer`, with only `accept` as an outcome (finding 3).
- **The offer and its funds are separate contracts.** The abstraction has to
  pair each offer with its locked token, via `inputHoldingCids`.

## Decisions requested

- Approve the stripped module, the replacement of the authorization model as
  written, and the ported tests.
- Whether the three findings are as expected by the token's authors, or
  should be reported.
