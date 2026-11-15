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

## D4. Actions record no exercise results

- **What.** An Exercise node records its choice (`archive`, or a choice with
  its arguments) but not the exercise result.
- **Why.** Target code in Stage 1 calls no choice whose result it reads, and
  commands are not code that could read one.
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
- **Classification.** Accepted by the maintainer (2026-11-15) without proof.
  Believed exact for properties about a single honest owner; an
  under-approximation in general.
- **Effect.** None so far.

## D8. A closed package set: only the target templates exist

- **What.** The ledger holds contracts of the target templates only, and only
  their choices can be exercised. Daml ledgers run any vetted package, whose
  code may exercise target choices and lend its signatories' authority.
- **Why.** Maintainer decision (2026-11-15): a closed package set corresponds
  to choosing a package vetting state in which only the target packages are
  vetted. Modelling other packages as arbitrary contracts (the open world of
  EXPERIMENT.md) is deferred. A first version of the model had it, at commit
  `b428f5f`.
- **Classification.** Under-approximation of an arbitrary vetting state;
  exact for a vetting state with only the target packages.
- **Effect.** None so far. Properties proved under D8 hold for such a vetting
  state only.

## D9. Commits have a single requester

- **What.** `Commit.requester : Party`. Daml commits may have several `actAs`
  parties, which jointly authorize the root actions.
- **Why.** Maintainer decision (2026-11-15): single-authorizer commits first,
  multi-authorizer commits later. A consequence: a `Token` for an owner other
  than the admin cannot be created by a root action (it needs both), so only
  the admin can mint, to itself, and tokens reach other owners by transfer.
- **Classification.** Under-approximation.
- **Effect.** None so far. Properties proved under D9 say nothing yet about
  commits with several requesters.
- **Kept** for all planned stages (maintainer, 2026-11-15); lifting it is
  deferred beyond them.

## D10. Commits have a single root command

- **What.** `Commit.cmd : Cmd`. A transaction is one root action with its
  consequences. Daml commits may submit several commands, one root action
  each, executed atomically.
- **Why.** Maintainer decision (2026-11-15), to simplify.
- **Classification.** Exact for reachable states. A commit with root commands
  `c₁ … cₙ` succeeds from `s` exactly when the commits `c₁`, …, `cₙ` (same
  requester, same ledger time) succeed in sequence from `s`, and it reaches
  the same final state. `exec` is sequential, with the same environment for
  every root, and ids come from one counter. The intermediate states are
  extra reachable states of the single-command model. Not proved; the
  argument is the definition of the multi-command `exec` at commit
  `cf51f0b`. A property of single transitions, such as ownership, does not
  carry over to a multi-command transition without composing it.
- **Effect.** None so far.
- **Kept** for all planned stages (maintainer, 2026-11-15); lifting it is
  deferred beyond them.


## D11. Some failure messages are shortened

- **What.** `requireMatchExpected` and the funds check of
  `consumeHoldingAmount` (U's `require'`) fail with only the first line of
  the Daml message, without the shown values. The deadline assertions fail
  with their message, without the time, and without Daml's error id and
  metadata (`failWithStatus`).
- **Why.** Showing Daml values needs `Show` instances that mirror Daml's
  formatting, and none of them matters to the ledger.
- **Also.** An exercise of a choice on a contract of the wrong template
  fails with "no controllers" (the model gives it none) rather than with
  Daml's type error.
- **Classification.** Exact for ledger states: a failing command fails in
  both, whatever the message.
- **Effect.** None on `balance_change`.
