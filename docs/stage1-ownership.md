# Stage 1: the ownership statement (proposal, REVIEW POINT)

The statement is `Stage1.ownership` in
[`SpliceLean/Stage1/Ownership.lean`](../SpliceLean/Stage1/Ownership.lean),
stated with `sorry -- pending property`. Every definition it depends on is in
that file, in [`SpliceLean/Ledger.lean`](../SpliceLean/Ledger.lean) and in
[`SpliceLean/Stage1/TestTokenV1.lean`](../SpliceLean/Stage1/TestTokenV1.lean).
After agreement it goes into `tests/SpliceLeanTests/Pins.lean`, and the proof
starts with the templates and zero choices, then adds one choice at a time.

## The statement

```lean
theorem ownership (p : Party) {s s' : State} {c : Commit TestToken Choice} {tx : List Action}
    (_hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx))
    {path : List Action} {n : Action} (hn : (path, n) ∈ nodes tx)
    (hchange : changesHoldingOf p n = true) :
    match consentPoint p path n with
    | none => p ∈ c.requesters
    | some e => OnOwnersBehalf p e
```

In words: take any reachable ledger, any valid commit on it, and any node of
its transaction that **changes a holding of `p`**, either by creating one (a
holding goes up) or by consuming one (a holding goes down). Find the node's
**consent point**: the innermost exercise, among the node itself and the
exercises enclosing it, that runs on `p`'s signature without `p` acting.
Then:

1. **No consent point:** `p` is a requester of the commit. `p` consented
   directly.
2. **The consent point is an exercise on another template's contract:** `p`
   signed that contract, so `p` consented through it. Its code is not
   mirrored (the open world), so nothing more can be said.
3. **The consent point is an exercise on a `TokenTransferOffer`:** the offer's
   sender is `p`, the exercise consumes the offer, and its only consequence is
   one of these:
   - a `Token` for the offer's **receiver**, for exactly the offered **amount**
     of the offered **instrument**, unlocked (paid out), or
   - the same `Token` for `p` (returned).
4. **The consent point is anything else:** impossible. This is the case that
   rules out everything else.

## The definitions it depends on

| Definition | File | What it says |
|---|---|---|
| `Reachable` | Ledger | from the empty ledger, by any sequence of commits that `applyCommit` accepts, by any requesters |
| `applyCommit`, `exec`, `exec1` | Ledger | a commit's commands, executed in order. Consistency: used contracts are active. Conformance: target creates satisfy `ensure`; target exercises run the mirrored body, with the choice's controllers as actors. Authorization: required authorizers are in the authorization context |
| `Update.create`, `.fetch`, `.archive` | Ledger | the same checks, for the target code |
| `Cmd`, `Action`, `Contract`, `OtherContract` | Ledger | commands in, transaction trees out. Other templates' contracts have any signatories, and their exercises have any consequences |
| `holdingView?`, `isHoldingOf` | Ownership | a holding is a `Token` (view: its `holding`) or a `TokenTransferOffer` (view: `transferHoldingView`, owner = sender), the closed `Holding` interface; `p`'s holdings are those whose view's owner is `p` |
| `nodes` | Ownership | every node of the transaction, in execution order, with its enclosing exercises |
| `changesHoldingOf p` | Ownership | a Create of a holding of `p`, or a consuming Exercise on one |
| `runsOnSignatureOf p`, `consentPoint p` | Ownership | an exercise whose input contract `p` signed and of which `p` is not an actor; the innermost such one, counting the node itself |
| `OnOwnersBehalf p`, `settledHolding` | Ownership | cases 2 and 3 above |

Why the consent point is the right notion: by cf-docs (`ledger-model-detailed.mdx`,
"Authorization context"), the authority below an exercise is its actors plus
the input contract's signatories. So if `p`'s authority is present at a node,
then going outwards from it, either `p` is an actor all the way up to the
root, and so a requester, or there is an innermost exercise where `p`'s
authority enters through `p`'s signature. A consuming exercise is its own
consent point when `p` signed the contract it consumes and does not act.
That is how the receiver's accept consumes the sender's offer.

## Why this is not a restatement of the ledger rules

Case 1 is the part that follows from the ledger rules alone, whatever the
choices do (EXPERIMENT.md: worth proving once, not the result). Cases 3 and
4 are about the code. They say what each target choice does when it runs on
`p`'s signature and `p` does not act:

| `p` signed | Choice, run by others | Statement's claim | Why (to be proved) |
|---|---|---|---|
| `Token` (owner) | `Archive` | does not arise | actors are the signatories, so `p` acts |
| `TokenTransferOffer` (sender) | `TransferInstruction_Accept` (receiver) | case 3: pays the receiver | T:83-91 |
| | `TransferInstruction_Reject` (receiver) | case 3: returns to `p` | T:72-78 |
| | `TransferInstruction_Withdraw` | does not arise | its controller is the sender, `p` |
| | `TransferInstruction_Update` (admin, `extraActors`) | does not arise | always fails (T:80-81) |
| | `Archive` | does not arise | `p` acts |
| `TokenRules` (as admin) | `TransferFactory_Transfer` (sender ≠ `p`) | case 4: never changes `p`'s holdings | inputs must be owned by the sender (T:264), outputs go to the sender |
| | `TransferFactory_PublicFetch` | case 4 | changes nothing |
| another template | anything | case 2 | open world |

Holdings going up are covered too. A new holding of `p` needs `p`'s
signature, so it has a consent point or `p` is a requester. The only target
choice that creates a holding of `p` on `p`'s signature alone is `Reject`
(case 3). The receiver's new token in `Accept` has the receiver acting, so
the receiver consented directly.

The multi-step workflow is covered by the same statement. An open offer is a
holding of its sender, so its creation is a change to the sender's holdings
and needs the sender's direct consent (or consent through another template's
contract the sender signed). No target choice creates one on the sender's
signature alone. Whatever happens to the offer later is then case 3.

## What the statement deliberately does not say

- **The deadline.** In TestTokenV1, `TransferInstruction_Accept` and `_Reject`
  do not check `executeBefore`. The API only says registries SHOULD NOT
  execute after it (TI:26-30). The new Daml Script test
  `test_finding_acceptAfterExecuteBefore` (`daml/stage1/.../Findings.daml`)
  confirms that the receiver can accept 8 days after a 7-day deadline. Before
  the accept, the sender's wallet already counts the amount as unlocked,
  because the lock expires at `executeBefore`. A clause "case 3 only before
  `executeBefore`" would therefore be **false**. I have left it out rather
  than state something false. The deadline does matter where the sender
  instructs the transfer (`TransferFactory_Transfer` checks it), but there the
  sender acts, so that is case 1.
- **Supply.** Nothing about total amounts per instrument. That is a later
  property.
- **The admin.** Every holding is co-signed by the instrument admin, so any
  change to it also needs the admin's authority. The statement is about
  owners, and the admin owns nothing by being admin.

## Questions for the maintainer

1. **The shape.** Do you agree with the statement, in particular with the
   consent point as what "with that owner's consent, given directly or
   through a contract they signed" means?
2. **The deadline.** Leave it out, as proposed? The alternative is to state it
   and record the counterexample (the Daml test above, and a Lean `example`
   once `Accept` is mirrored) as the outcome.
3. **D7 (DEVIATIONS.md).** The model checks authorization and consistency for
   every party. cf-docs only guarantees this for honest parties. I believe
   this makes no difference for a property about a single honest owner,
   because the submitter can name any parties as requesters. But it is not
   proved. Should I accept it, prove it, or model an explicit set of honest
   parties?
4. **Reachability.** `_hs : Reachable …` is a hypothesis that the Stage 1
   proof is not expected to need, because the claim is about what each step
   does. I kept it so the statement has the form the brief asks for, and
   because later stages will need invariants. Keep it?
