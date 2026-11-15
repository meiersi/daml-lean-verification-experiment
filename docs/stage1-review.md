# Stage 1 review: `TestTokenV1`, interfaces inlined (REVIEW POINT)

End of Stage 1, 2026-11-15. This is the review point "the end of each stage,
before the next one starts" (EXPERIMENT.md). The detailed record is in
[JOURNAL.md](../JOURNAL.md). The property statements, and how they evolved,
are in [stage1-ownership.md](stage1-ownership.md).

## Done, against the brief

| EXPERIMENT.md, Stage 1 "done when" | Status |
|---|---|
| The ported Daml Script tests pass on the stripped-down module | Yes. `daml/stage1/`: 14 ported tests, plus one findings test. The module was reviewed at `089de67` |
| Ownership is proved for all its transfer choices | Yes, for all six choices: `ownership`, plus `total_supply` and `offer_consent` |
| The Lean test runs through the transfer | Yes. `tests/SpliceLeanTests/Stage1.lean` (56 `#guard`s): the admin mints and transfers to alice; alice sends bob 10; bob accepts, and the holding changes owner. Every ported Daml test has a Lean counterpart |
| The journal says what to change before Stage 2 | Yes, below and in the journal |

## The properties (pinned, proved)

**Headline (added after this review was first written):** `refines`, the
token code refines a nine-step escrow spec, and its corollary `settle_once`
(an offer is accepted, rejected or withdrawn at most once). See
[stage1-escrow.md](stage1-escrow.md). The three properties below remain
pinned: they state facts about commands and supply that `refines` does not.

All of them are proved without `sorry`. Their axioms are
`[propext, Classical.choice, Quot.sound]`, pinned in
`tests/SpliceLeanTests/Pins.lean`.

| Property | File | In words |
|---|---|---|
| `ownership` | `Stage1/Ownership.lean` | In a commit by someone else, `p`'s balance of an instrument is unchanged, unless the requester accepts an offer `p` sent them; then it falls by exactly the offered amount |
| `offer_consent` | `Stage1/Consent.lean` | Every active offer was created by a commit its sender submitted, whose command named exactly the offer's transfer: a direct create (only by the admin, for its own offer), or `TransferFactory_Transfer` expecting the instrument admin |
| `total_supply` | `Stage1/Supply.lean` | An instrument's supply changes only through a root create or archive of a holding of it owned by the instrument admin, submitted by that admin, and then by exactly that amount. No choice changes supply |

**Revision agreed after this review was written** (see
[stage1-ownership.md](stage1-ownership.md), "Commands without actors"):
commands no longer name actors, as in the Ledger API, so the three
statements lose their `actors` existentials and say more (the rows above
already describe the revised versions). The maintainer approved
the revision and its pins (2026-11-15).

Together: your balance falls without you submitting only through an offer
whose exact terms you submitted earlier, and only the admin can mint or burn.

## How the proofs are built

```
Ledger.lean          the ledger model: commands → transactions; Reachable, Run
LedgerLemmas.lean    generic facts: unique ids (WF), sums over the ACS, lookups
                     after add/remove, Update run lemmas (*_ok), exec1 facts
Stage1/TestTokenV1   the mirror (types, templates, six choices, helpers)
Stage1/Holdings      holdings, balances, weights (any (owner, instrument) filter),
                     and weightDelta, the exact change of a weight per command
Stage1/Bodies        body_spec: one lemma per choice body. The ACS stays well
                     formed, every weight changes by weightDelta, and new offers
                     come only from TransferFactory_Transfer for exactly their
                     transfer. Lifted to commits: applyCommit_weight, reachable_wf
Stage1/Ownership     balance_change (key lemma) → ownership
Stage1/Supply        total_supply, from applyCommit_weight
Stage1/Consent       run_wf, step_offer → offer_consent
```

The code is analysed exactly once, in `body_spec`. Each property adds only
reasoning at the ledger level: authorization, and induction over runs.

## Deviations (DEVIATIONS.md)

| | What | Classification |
|---|---|---|
| D1 | `Decimal` as `Rat` | over-approximation |
| D2 | time unbounded; each commit picks its ledger time | over-approximation |
| D3 | contract ids from a counter | exact, up to renaming |
| D4 | exercise results not recorded | exact for states |
| D5 | no privacy | over-approximation |
| D6 | no rollback nodes | exact for states |
| D7 | authorization and consistency enforced for every party | accepted (maintainer) |
| D8 | closed package set: only the target templates | maintainer decision; exact for that vetting state |
| D9 | single requester | under-approximation (maintainer decision) |
| D10 | single root command | exact for reachable states |
| D11 | shortened failure messages | exact for states |

D8 and D9 bound what the properties say: they hold for a ledger on which only
the target packages are vetted, and for single-requester commits.

## Findings

1. **Accept and reject ignore the deadline.** `TransferInstruction_Accept`
   and `_Reject` do not check `executeBefore`. Daml test:
   `test_finding_acceptAfterExecuteBefore`; Lean test: accept at time 1000,
   after a deadline of 100. The API says only that registries SHOULD NOT
   execute after it. The properties leave deadlines out, as decided.
2. **Fake holdings (unconfirmed, Stage 2).** In the original code,
   `consumeHoldingAmount` accepts any `Holding` and checks only its view. A
   holding of another template, signed by the sender alone, could mint
   admin-signed tokens. Stage 1 closes the interface, so the question does
   not arise here. Under D8 it depends on which implementations of `Holding`
   are vetted.
3. **Minting needs two parties.** With single-requester commits (D9), only
   the admin can mint or burn, and only its own holdings; tokens reach others
   by transfer. Likewise only the admin can create an offer directly, as its
   sender; everyone else goes through `TransferFactory_Transfer`.

## Retrospective

**What worked.**
- **Commands in, actions out.** The model is executable: every ported test
  runs in Lean, and conformance holds by construction.
- **An exact per-choice characterisation.** `balanceDelta`, generalised to
  `weightDelta`, is "what the choice creates minus what it consumes". It let
  the statement grow one clause per choice, and it gave supply for free.
- **Proofs that follow the code.** `_ok` lemmas, one per primitive and per
  helper, make a body proof follow the body line by line.
- **Review shaped the statements.** Maintainer review turned an over-general
  open-world statement into short ones that can be checked: `ownership` (the
  property), with the strengthened lemma it needs called out, then supply,
  then consent across the two steps of a transfer.

**What was hard.**
- Finding the statement took four rounds. The decisive simplifications were
  the maintainer's: a closed package set, single requesters, single
  commands, and per-choice equalities.
- Proof-engineering traps, each recorded in the journal:
  - `obtain` does not shadow a hypothesis bound by a match arm;
  - a nested induction sent `simp` into a recursion loop, while one exact
    equation worked;
  - in the consent proof, the action lists had to be kept as equations.

**Infrastructure added at the end of the stage** ("Revisit regularly"):
- weights generalising balances, so the body analysis is shared by balance
  and supply;
- `body_spec`, so the body analysis is also shared by consent.

## Before Stage 2

1. **Decide the vetting state** (maintainer). *Superseded 2026-11-15: Stage 2
   is now allocations, with interfaces still inlined, so `Holding` stays
   closed and this question waits until interfaces are added.* The original
   item: Stage 2 reopened `Holding`.
   Under D8, which packages count as vetted decides whether a foreign
   implementation of `Holding` can be passed to `TransferFactory_Transfer`.
   With only the token-standard API packages and TestTokenV1 vetted,
   `total_supply` should carry over. With an arbitrary further vetted
   implementation, finding 2 needs to be settled first, probably with a Daml
   test against the original packages.
2. *Done 2026-11-15 (`LedgerEffect.lean`).* **Lift the commit-level skeleton into `Ledger`.** Make "each body
   satisfies its spec" an obligation, so that `applyCommit_weight`,
   `reachable_wf` and `run_wf` become generic. Each stage would then only
   prove its `body_spec`.
3. *Done 2026-11-15 (`Daml/Helpers.lean`).* **Move the Daml stdlib helpers** (`require`, `requireMatchExpected`, the
   deadline assertions) and their `_ok` lemmas into `SpliceLean/Daml/`, for
   reuse.
4. **D9/D10 stay for all planned stages** (maintainer, 2026-11-15: "we
   don't need it for any of the planned stages, let's push it out"). When
   lifted, multiple requesters would change `ownership`'s hypothesis to
   `p ∉ requesters` and the minting story; `balance_change` and
   `total_supply` would need only small changes.
5. **Candidate properties** that need reachability beyond unique ids, for
   later: no negative balances; no locked `Token`; the sender of an offer can
   always withdraw it (liveness).

## Decisions requested

- Approve the end of Stage 1.
- What replaces TestTokenV2's custom authorization (EXPERIMENT.md, Stage 2,
  step 1).
- Whether to do items 2 and 3 before starting Stage 2 (recommended).
