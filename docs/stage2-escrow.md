# Stage 2: the escrow spec with locks (PROPOSAL, awaiting review)

2026-11-15. Step 3 of Stage 2 (EXPERIMENT.md): the escrow spec and
abstraction for TestTokenV2's V1 transfer path, compared with Stage 1's
([stage1-escrow.md](stage1-escrow.md)). The Lean is in
[`SpliceLean/Stage2/Escrow.lean`](../SpliceLean/Stage2/Escrow.lean); `refines`
is stated with `sorry -- pending property`. Nothing is proved or pinned yet.
The mirror it is stated over is `SpliceLean/Stage2/TestTokenV2.lean` (commit
`473cb94`).

## How the abstraction fares: the short answer

The **shape carries over**: free amounts, pending instructions by id, a
fresh-id counter, one step per commit taken by the requester, and the same
helpers (`credit`, `put`, drop). **Three things are new**, and each comes
from a real difference in the code:

1. **Locks are first-class.** In V1 the offer *was* the escrowed holding, so
   "pending" covered both. In V2 the amount sits in a separate locked token,
   so the abstract state gets a third component, `locked`. An instruction
   points to its locks through its inputs.
2. **Time.** A lock expires at the transfer's deadline. From then on the
   token is the sender's to spend, with no step at all. The abstraction does
   not depend on time: each lock records its expiry, and time enters only as
   a step precondition ("at the commit's ledger time this lock has expired").
   A time-indexed abstraction ("free = unlocked or expired by now") would be
   simpler to read. But the model lets every commit pick its ledger time
   (D2), so abstract runs would not chain across commits.
3. **Minted amounts.** A mint offer is pending with no lock behind it. It
   carries its amount itself (`mintAmount`), and accepting it creates value.

The cost: 12 step constructors instead of 9. Half of them are the admin
acting on its own holdings and instructions; they are listed separately so
that each one is plain.

## The abstract state

| Component | Meaning | Abstraction (from the ACS) |
|---|---|---|
| `free p i` | `p`'s unlocked amount of `i` | sum of `p`'s unlocked `Token`s of `i` |
| `locked c` | the locked token `c`: owner, instrument, amount, expiry | each `Token` with a lock |
| `pending c` | the instruction `c`, as it is (transfer with its input locks, minted amount) | each `TokenTransferOffer` |
| `nextId` | fresh-id counter | the ledger's |

## The steps

Each step is taken by one party at a ledger time `now`. Every step may
advance the counter, and new entries get fresh ids.

| Step | By | Precondition | Effect |
|---|---|---|---|
| `instruct` | the sender `p` | `requestedAt ≤ now < executeBefore`; receiver ≠ sender; `0 < amount ≤ free p i + Σ E`, where `E` are `p`'s locks of `i` that have expired at `now` | `free p i += Σ E − amount`; the locks `E` go; a new lock `L` of `amount` until `executeBefore`; the instruction pending, with input `[L]` |
| `consolidate` | `p` (transfer to oneself) | the same funds condition | `free p i += Σ E`; the locks `E` go |
| `accept` | the receiver | `now < executeBefore`; the input locks are present, the sender's, of `i`; `amount ≤ Σ inputs + mintAmount` | the receiver gets `amount`; the input locks go; any excess of the locks over the amount returns to the sender; the instruction goes |
| `cancel` | receiver or sender (reject / withdraw) | `now < executeBefore`; the input locks as above | the input locks go; the sender gets `amount` back (nothing for the mint account); the instruction goes |
| `expireCancel` | receiver or sender | `executeBefore ≤ now` | the instruction goes; its locks **stay**: they have expired, so they are the sender's to spend |
| `offerMint` | the admin | `offeredAt ≤ now`, `0 < amount` | a pending instruction from the mint account, deadline 7 days, `mintAmount = amount` |
| `adminFree` | the admin | the admin's free amount stays ≥ 0 | creates or archives an unlocked holding of its own |
| `adminLock` / `adminUnlock` | the admin | its own | creates or archives a locked holding of its own |
| `adminOffer` / `adminUnoffer` | the admin | sender is its own account or the mint account | creates or archives an instruction directly |
| `stutter` | anyone | | nothing |

Who may cancel is exactly the V1 controllers: the receiver's owner rejects,
and the sender's owner withdraws. For the mint account that is the V1 stub
party (`specialAccountOwnerStubV1`). The model, like the ledger, does not
stop a commit from naming any party as requester, so the spec allows the stub
party to withdraw a mint offer. In practice nobody hosts it.

## The theorem

```lean
theorem refines (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    Escrow.Step (abstraction s) c.requester c.now (abstraction s')
```

Compared with Stage 1, the step also takes the commit's ledger time.

## What can be read off

- **Consent.** Only the sender's owner can lock their amounts in an
  instruction (`instruct`). Only the receiver can make them the receiver's
  (`accept`). The admin acts only on its own holdings and instructions, and
  on the mint account.
- **Exactness.** Accepting moves exactly `amount` to the receiver, and only
  the instruction's own locks are consumed. Cancelling before the deadline
  returns exactly `amount` to the sender.
- **Escrow before the deadline.** A lock that has not expired is consumed
  only by `accept` or `cancel` of the instruction that names it. It cannot be
  spent: `instruct` and `consolidate` take expired locks only.
- **Release after the deadline.** No accept. Cancelling removes only the
  instruction. The sender can spend the expired lock without anyone's step
  (`instruct` or `consolidate` with it in `E`). This is the behaviour B2
  asked for.
- **Once.** An instruction is settled at most once, and ids are fresh, so
  Stage 1's `settle_once` should carry over unchanged in form.

## How the pinned Stage 1 properties translate

| Stage 1 | Stage 2 |
|---|---|
| `refines` | this proposal |
| `settle_once` | same statement for Stage 2's choices; the proof reuses the spec-level argument |
| `ownership` (balance falls in someone else's commit only by an accept of one's own offer) | A balance should be free plus locks owned. It falls in someone else's commit only when the receiver accepts one's instruction, by exactly the amount (and an excess of the locks returns). A reject before the deadline moves locks to free, so the total is unchanged |
| `total_supply` (only the admin's own creates and archives change supply) | Supply also changes when a **mint offer is accepted**, in the receiver's commit, by the minted amount. The admin consented earlier, by offering. So the statement becomes: supply changes only by the admin's own creates and archives, or by accepting an instruction whose sender is the admin's account or the mint account |
| `offer_consent` (every offer was created by its sender, naming its transfer) | An instruction was created by its sender's owner through the factory, naming the transfer; or by the admin (`offerMint`, or directly from its own or the mint account) |

## Design choices to review

1. **Locks and time as above**, instead of a time-indexed abstraction. The
   reason is D2: ledger times of successive commits are unconstrained in the
   model.
2. **Instructions are kept as they are**, including their input list and
   minted amount, with general formulas for `accept` and `cancel`. For
   instructions made by the factory, the inputs are exactly one lock of
   exactly the amount, until the deadline; that could be stated as an
   invariant (a corollary). The general formulas are needed because the
   admin can create instructions directly with any of its own locks as
   inputs.
3. **Six admin steps.** They could be merged into one coarse step: "the
   admin changes anything that is its own". That reads shorter, but says
   less.
4. **`consolidate` and the admin steps carry no time conditions.** The spec
   is weaker than the code there. The deadlines do not affect the abstract
   state on those paths.
5. **What to pin**, once agreed: `Escrow.LockEntry`, `expired`, `State`,
   `Step` with `credit`, `put`, `dropAll`, `lockSum` and `LocksOf`;
   `freeOf`, `lockOf?`, `offerOf?`, `abstraction`; the statement of
   `refines`.

## Expected proof

By cases on command, template and choice, as in Stage 1, but on the
groundwork. Every commit has the effect of its transaction
(`applyCommit_effect`): what it creates and consumes determines `free`,
`locked` and `pending` exactly. So each case needs only a lemma saying what
that choice's transaction creates and consumes. The recursion in
`sumAndArchiveHoldings` needs one lemma per input check. The invariant
"amounts are positive" comes from the generic `Reachable.ensure`. I expect
the proof to be shorter than Stage 1's `step_escrow`, despite the larger
spec. That is the test of the groundwork.

The abstraction is checked on the scenario in
`tests/SpliceLeanTests/Stage2.lean`: instruct, accept, and withdraw after
the deadline.

## Decisions requested

- The spec and abstraction as written, or changes to them (items 1-4).
- Whether to translate the Stage 1 properties as in the table, and which to
  pin for Stage 2.
