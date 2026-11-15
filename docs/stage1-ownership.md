# Stage 1: the ownership statement (proposal, REVIEW POINT)

The statement is `Stage1.ownership` in
[`SpliceLean/Stage1/Ownership.lean`](../SpliceLean/Stage1/Ownership.lean),
stated with `sorry -- pending property`. Every definition it depends on is in
that file, in [`SpliceLean/Ledger.lean`](../SpliceLean/Ledger.lean) and in
[`SpliceLean/Stage1/TestTokenV1.lean`](../SpliceLean/Stage1/TestTokenV1.lean).
After agreement it goes into `tests/SpliceLeanTests/Pins.lean`. The proof then
starts with the templates and zero choices, and adds one choice at a time.

This is the second version. The first one located consent node by node, at a
"consent point" in the transaction tree, in an open world of other templates.
After review (2026-11-15), the maintainer asked for three changes:

- a constraint on state transitions (ACS before, transaction, ACS after);
- a closed package set (DEVIATIONS.md, D8);
- single-requester commits (D9);
- and then single-command commits (D10).

## The statement

```lean
theorem ownership (p : Party) {s s' : State} {c : Commit TestToken Choice} {tx : Action}
    (_hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx))
    (hp : c.requester ≠ p) :
    ∃ accepted rejected : List Transfer,
      (∀ t ∈ accepted ++ rejected, t.sender = p) ∧
      (holdingsOf p s ++ rejected.map (settledHolding · p)).Perm
        (holdingsOf p s' ++ (accepted ++ rejected).map transferHoldingView) ∧
      ∃ others, (createdTokens tx).Perm
        (accepted.map (fun t => settledHolding t t.receiver) ++ others)
```

In words: take a reachable ACS `s` and a valid commit whose requester is not
`p`, producing the transaction `tx` and the ACS `s'`. Then `p` consented only
through transfer offers `p` sent, and the transition does only what those
offers say. Some of `p`'s offers are consumed, `accepted` ones and `rejected`
ones, and:

- **`p`'s holdings balance:** `p`'s holdings before, plus the returned
  amounts of the `rejected` offers, equal `p`'s holdings after, plus all the
  consumed offers. A returned amount is a holding of `p` for the same
  instrument and amount, unlocked. The two sides are compared as multisets of
  holding views.
- **The receivers are paid:** among the tokens the transaction creates is,
  for each `accepted` offer, one for its receiver, for the same instrument and
  amount, unlocked.

What this rules out, when `p` does not submit:

- any change to `p`'s `Token`s;
- any new holding of `p` other than a returned amount, including new offers
  from `p`;
- any consumed offer of `p` whose amount does not end up either back with `p`
  or with its receiver.

When `p` is the requester, `p` consented directly, and the statement says
nothing.

## The definitions it depends on

| Definition | File | What it says |
|---|---|---|
| `Reachable` | Ledger | from the empty ledger, by any sequence of commits that `applyCommit` accepts, by any requesters |
| `Commit`, `applyCommit`, `exec1`, `Cmd` | Ledger | a commit has one requester, a ledger time and one command. `exec1` runs it, producing a single root action and checking consistency (used contracts are active), conformance (`ensure`; exercises have the choice's controllers as actors and run the mirrored body) and authorization (required authorizers are in the authorization context: the requester for root actions, and below an exercise its actors plus the input contract's signatories) |
| `Update.create`, `.fetch`, `.archive` | Ledger | the same checks, for the actions of choice bodies |
| `State`, `Action` | Ledger | the ACS (active contracts and the next fresh id), and the transaction: one root action with its consequences |
| `holdingView?`, `holdingsOf` | Ownership | a holding is a `Token` (view: its `holding`) or a `TokenTransferOffer` (view: `transferHoldingView`, whose owner is the sender), following the closed `Holding` interface. `p`'s holdings are the views in the ACS whose owner is `p` |
| `nodes`, `createdTokens` | Ownership | the transaction's nodes in execution order, and the views of the `Token`s it creates |
| `settledHolding` | Ownership | an unlocked holding of a transfer's instrument and amount for a given owner |
| `transferHoldingView` | TestTokenV1 | the offer's view, mirrored from T:297 |

## How each choice is expected to satisfy it

With one requester `r ≠ p` and only the target templates, `p`'s authority can
enter a transaction only through a contract `p` signed: a `Token` `p` owns, an
offer `p` sent, or `TokenRules` if `p` is the admin. Choice by choice (to be
proved):

| Choice | Effect on `p`'s holdings when `r ≠ p` submits |
|---|---|
| `Archive` of `p`'s `Token` or offer | impossible: the controllers are the signatories, `p` among them |
| `TransferInstruction_Accept` (receiver) on `p`'s offer | the offer goes into `accepted`; the receiver's token is created (T:83-91) |
| `TransferInstruction_Reject` (receiver) on `p`'s offer | the offer goes into `rejected`; `p`'s token returns (T:72-78) |
| `TransferInstruction_Withdraw` on `p`'s offer | impossible: the controller is the sender, `p` |
| `TransferInstruction_Update` | always fails (T:80-81) |
| `TransferFactory_Transfer` (sender `r`) | changes none of `p`'s holdings, even when `p` is the admin: inputs must be owned by the sender (T:264), and the outputs go to the sender |
| `TransferFactory_PublicFetch` | changes nothing |

## What the statement deliberately does not say

- **The deadline** (left out, maintainer 2026-11-15). `Accept` and `Reject`
  do not check `executeBefore`. The Daml Script test
  `test_finding_acceptAfterExecuteBefore` confirms this.
- **Supply.** No total amounts per instrument; `others` in the second clause
  is unconstrained.
- **Holdings created and consumed within one transaction.** The statement
  compares ACSs, so these do not appear. They can only arise from what the
  transaction's own choices do.

## Open question

**Reachability.** `_hs : Reachable …` is not expected to be needed for
Stage 1, because the claim is about one step. I kept it because the brief asks
for statements about reachable states, and later stages will need invariants.
Keep it?
