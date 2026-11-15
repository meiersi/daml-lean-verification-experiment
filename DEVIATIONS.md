# Deviations of the Lean mirror from Daml semantics

One entry per difference. Each entry gives: **what** differs; **why**;
**classification** (exact, over-approximation, or unreachable by invariant,
with the proof named); and the **effect** on each property proved so far.
Entries are never deleted; a deviation that is removed gets a closing note.

"Over-approximation" means the mirror reaches more states than Daml does,
which is sound for safety properties such as ownership. "Exact" means the
reachable ledger states are the same, up to the stated renaming.

Stage 1 mirrors the stripped-down Daml of `daml/stage1/`, not the original
module. The header of `daml/stage1/daml/Splice/Testing/Tokens/TestTokenV1.daml`
lists what that stripping changed (closing the `Holding` interface above
all); those are differences of the target, reviewed at commit `089de67`, and
are not repeated here.

No property is proved yet, so every entry's effect is "none so far".

## D1. `Decimal` is an exact rational

- **What.** `Daml.Decimal := Rat`. Daml's `Numeric 10` has 10 decimal places,
  38 digits of precision, and fails on overflow; multiplication and division
  round.
- **Why.** EXPERIMENT.md's default: total, exact, executable.
- **Classification.** Over-approximation, for the operations Stage 1 uses
  (`+`, `-`, `sum`, comparisons): on values Daml can represent they agree, and
  the mirror additionally admits values Daml cannot (more digits, beyond the
  range), where Daml would fail. Stage 1 multiplies and divides nothing.
- **Effect.** None so far.

## D2. Time is an unbounded integer, and each commit picks its ledger time

- **What.** `Daml.Time := Int` (microseconds), without Daml's range of years
  1 to 9999. Each `Commit` carries a ledger time `now`, chosen freely by the
  submitter; `isLedgerTimeGE t` is `t ≤ now`. Canton constrains ledger time
  (bounded skew from record time; not before the ledger time of the inputs'
  creation), and the model does not.
- **Why.** Only the deadline checks of `TransferFactory_Transfer` read the
  time, and a safety property must hold whatever time a submitter picks.
- **Classification.** Over-approximation.
- **Effect.** None so far.

## D3. Contract ids come from a counter

- **What.** A contract id is a `Nat`, allocated from `State.nextId`. Daml ids
  are hashes (with suffixes), and `ContractId Token` is typed.
- **Why.** Executable and deterministic. Target code uses ids only for
  equality and lookup, and a fetch checks the template, as Daml's does.
- **Classification.** Exact, up to renaming of ids: in both, every create
  gets an id never used before.
- **Effect.** None so far.

## D4. Actions record no choice arguments of other templates and no results

- **What.** An Exercise node records its choice as `ChoiceRef` (`archive`, a
  target choice with its arguments, or a number for another template's
  choice), and no exercise result.
- **Why.** Other templates' code is not mirrored. Its commands list their
  consequences directly, so they need neither arguments nor results. Target
  code in Stage 1 calls no choice whose result it reads.
- **Classification.** Exact for ledger states.
- **Effect.** None so far.

## D5. No privacy: any authorized party may use any active contract

- **What.** A command may fetch or exercise any active contract, provided the
  authorization rules hold. Daml also requires the submitting participant to
  know the contract (as a stakeholder, by divulgence, or by explicit
  disclosure).
- **Why.** EXPERIMENT.md: privacy comes in only when a property depends on it.
- **Classification.** Over-approximation.
- **Effect.** None so far.

## D6. No rollback nodes

- **What.** Daml-LF has `try … catch` (rollback nodes): a subtransaction can
  be rolled back and the transaction continue. The model has no rollback
  nodes.
- **Why.** A rolled-back subtransaction leaves the active contracts as they
  were (`_refs/canton/community/daml-lf/spec/transaction.rst`, "rollback").
  The Stage 1 target code catches nothing.
- **Classification.** Exact for ledger states: a transaction with rollback
  nodes reaches the same state as the transaction without them. The
  transactions themselves differ (the rolled-back nodes are missing).
- **Effect.** None so far.

## D7. Authorization and consistency are enforced for every party

- **What.** Every commit is checked as *valid* in the sense of cf-docs (all
  parties). cf-docs only makes the Canton protocol guarantee *validity for the
  honest parties P* (`ledger-model-detailed.mdx`, "Validity"): consistency for
  contracts with a signatory in P, and authorization only for the required
  authorizers in P.
- **Why.** A model with an explicit set of honest parties is more complex,
  and for a property about one owner `p` it is expected not to matter. The
  submitter can name any set of parties as requesters, so the adversary
  already has every party's authority except `p`'s (and that of whoever `p`
  depends on), and every contract `p` signs is checked in both settings.
- **Classification.** Not yet classified. It is believed exact for properties
  about a single honest owner, but this is not proved, and it is an
  under-approximation in general. Raised for review with the first property
  statement.
- **Effect.** None so far.
