# Stage 0: repository setup proposal

Status: **proposed; the maintainer's answers of 2026-11-15 are folded in**
(see the end). Nothing below is built yet.

This document has two parts. The first surveys what the reference projects do
and which of their practices fit an experiment of this size. The second
proposes this repository's setup. Each rule in the setup names the fixed rule
of [EXPERIMENT.md](EXPERIMENT.md) that it enforces. Open questions for the
maintainer are at the end.

Sources were read on 2026-11-15:

- [leanprover/con-leche](https://github.com/leanprover/con-leche) at `5d910c4`
- [kim-em/hex-dev](https://github.com/kim-em/hex-dev) at `3a1b9813`
- [kim-em/lean-zip](https://github.com/kim-em/lean-zip) at `2f7a63f`
- [leanprover/skills](https://github.com/leanprover/skills) at `7d3da02`
- Leonardo de Moura's talk "Scaling Lean for AI"

The Kiro blog post was skipped, on the maintainer's instruction.

## Part 1: what the reference projects do

### con-leche: a verified checker, written by agents under close supervision

- **Journal as design record.** `DESIGN.md` opens with the standing design and
  continues with dated records. Agents append a record when a decision
  changes. `OVERVIEW.md` holds only current facts, with no history.
- **The human owns the README.** Agents may fix links and re-sync quoted code,
  and nothing else. Anything the README should say differently is reported,
  not written.
- **Statement pinned apart from its proof.** `ConLeche/Challenge.lean` states
  the headline theorems with `sorry` and as few imports as possible, for a
  reader to review. `comparator.json` lets the
  [Comparator](https://comparator.live.lean-lang.org/) tool check that
  `MainTheorem.lean` proves exactly these statements using only the permitted
  axioms. `tests/challenge.sh` diffs the `#check` of each named theorem
  against the solution, so the challenge cannot drift unnoticed.
- **Axiom pin.** A test module `#print axioms` each capstone under
  `#guard_msgs`. A `sorry` or a new axiom changes the output and fails
  `lake test`.
- **Trust-surface gate.** A script, with a real lexer rather than a regex,
  rejects `unsafe`, `implemented_by` and `native_decide` outside an
  allowlist. `#print axioms` cannot see those escapes, so the two gates
  complement each other.
- **Warning-free gates.** CI greps the `lake build` and `lake test` logs for
  `warning:`.
- **Process rules.** One feature at a time, each landing with its tests. No
  `sorry` on a landed branch. When restructuring, repair the proofs rather
  than keep the old code around. Stage files by explicit path.
- **Too heavy for us:** a 114k-line journal, about a dozen gate scripts,
  layering fences across five libraries, multi-lane worktrees with
  `merge --no-ff`, and performance arenas. These grew out of a much larger
  code base and team.

### hex-dev: humans write the specifications, agents write code and proofs

- **The SPEC is immutable to agents.** Agents may fix a clause only when it is
  internally contradictory or mathematically impossible, and must give the
  reason. Reports never override the SPEC.
- **Directives are hypotheses.** If an assigned statement is unsound (missing
  hypotheses, vacuous quantifiers) or unprovable, the agent stops, posts the
  counterexample or the gap, and does not weaken the statement. This is our
  fixed rule, and their wording of it is worth copying.
- **Placeholders are for proofs only.** `sorry` is allowed in a theorem body,
  never in a `def`. Every `def` ships with its final implementation: no stubs
  and no wrong-but-plausible returns.
- **Fallback discipline.** A partial function made total with a fallback value
  must be classified as either *unreachable by invariant* (with a proof) or
  *audited emergency value* (with a rationale). This maps directly onto our
  partiality question and our deviations register.
- **Conformance before proof.** "No point proving theorems about wrong
  implementations." Implementations are tested against an independent oracle
  before the proof work starts.
- **One headline theorem per library,** plus only the lemmas it needs. Lemma
  collections that never compose into the headline are dead weight.
- **CI: extend, don't fan out.** There is one job, and new checks extend its
  script.
- **Naming.** Short verb–noun names, with qualifiers in namespaces.
- **Too heavy for us:** a planner agent that dispatches GitHub issues, phase
  counters in `libraries.yml`, per-turn progress files, auto-merging PRs, and
  release mirroring. These solve parallelism across many workers and about 80
  libraries.

### lean-zip: a verified DEFLATE, optimised under the proof

- **Three levels of specification:** (1) tautological, `f x = fImpl x`, to be
  avoided; (2) characterising properties, the gold standard; (3) algorithmic
  correspondence, acceptable only when the algorithm *is* the spec. Our
  ownership property has to be level 2. The brief already points this way:
  the part that follows from Daml's authorisation rule alone "is not the
  result".
- **Proof discipline.** Check the intermediate state rather than writing long
  tactic blocks blind. Never retry the same approach more than three times;
  each retry must be fundamentally different. Never remove a working theorem.
  No `native_decide`.
- **A Lean-specific trap that bites us:** `for … in` and `while` loops compile
  to opaque `loop` functions that proofs cannot unfold, so use structural
  recursion instead. `consumeHoldingAmount` uses `forA`, so the mirror should
  write it as recursion over the list.
- **Agent setup.** `.claude/settings.json` enables the official `lean` plugin
  from `leanprover/skills`. `CLAUDE.md` is 75 lines.
- **Commits.** Each commit builds and passes the tests, and makes one logical
  change.

### leanprover/skills: the official Lean agent skills

- `lean-proof`: one tactic at a time with diagnostics checked after each;
  fix errors in priority order (syntax, then types, then unsolved goals, then
  lints); work on the hardest case first and `sorry` the easy ones; clean up
  the proof once it works.
- The other skills cover lean4 and Mathlib development (bisecting, PRs, MWEs)
  and are irrelevant here. Install the plugin and use `lean-proof`; write no
  project skills until a struggle recurs.

### "Scaling Lean for AI": what the talk adds

- **"The statement / specification is our responsibility."** The human side of
  the loop is reviewing statements, not proofs. This supports our review point
  on statements and their definitions.
- **Comparator challenges and `lake check`** (Lean v4.35). A `Challenge.lean`
  holds "the statement only, with minimal dependencies, for review".
  `lake comparator` checks a solution against it. `lake check` exports the
  development and rechecks it outside the build, and `--paranoid` adds five
  independent checkers.
- **Cedar (AWS)** keeps an executable Lean model alongside the production
  code, about 10× smaller, and checks the two against each other with
  differential random tests. That is the closest published analogue to our
  Daml-to-Lean mirror. Differential testing is the natural next step after
  ported Daml Script tests.
- **lean-beam** (an agent interface to the Lean server) ships in v4.36,
  planned for 2026-11-16. Adopt it later, not now.

## Part 2: proposed setup

The principle is the minimum that keeps the fixed rules enforceable by a
check, plus a few written rules for the agent. Gates are added when a stage
needs them, not up front.

### Toolchain and dependencies

- **Lean `v4.35.0`** (stable, 2026-10-12). It includes `lake check` and
  `lake comparator`. Bump at a stage boundary, not mid-stage.
- **No Lake dependencies, Mathlib included.** Lean core's `Rat` should be
  enough for the `Decimal` default; the first increment will confirm it. If a
  proof later needs Mathlib, the maintainer decides.
- **Splice pinned at release `0.10.2`** (`e214318`, 2026-11-12). The pin is
  recorded in `scripts/refs.tsv`. Mirror citations use the form
  `token-standard/examples/…/TestTokenV1.daml:L42`, relative to this commit.
  The Stage 1 target files are identical to Splice main at `d4026b5`, where
  this survey first read them.
- **Reference checkouts** (`scripts/fetch-refs.sh` puts them in `_refs/`,
  which is gitignored; they are read-only aids for decisions, never built).
  The revisions are the ones Splice 0.10.2 uses:
  - `canton` at v3.7.3, the runtime Splice deploys
    (`nix/canton-sources.json`);
  - `canton` also holds the Daml-LF engine and **the Daml-LF specification**
    (`community/daml-lf/spec/daml-lf-2.rst`, with `transaction.rst`), the
    reference for the semantics of the mirror. In 3.x it moved there from the
    Daml repo;
  - `daml` at internal-3.5.2, the SDK that compiles Splice's Daml
    (`sdk-version`), for the stdlib and the compiler's desugaring;
  - `cf-docs` at HEAD, the unified Canton documentation, for the ledger
    model (authorization, consistency).

  A decision that rests on one of these cites the file and the checkout.
- **Daml SDK `3.5.2`** (Splice's `sdk-version`), installed with `dpm` from
  `get.digitalasset.com`. That host currently needs a firewall approval; see
  the open questions.

### File layout

```
AGENTS.md            agent instructions (CLAUDE.md is a symlink to it)
README.md            the maintainer's; agents report, don't edit
docs/EXPERIMENT.md   the brief; the maintainer's
docs/stage0-setup.md this document
docs/references.md   what each reference checkout is for, where to look
JOURNAL.md           short dated entries, newest last
DEVIATIONS.md        register of every Lean-vs-Daml difference
scripts/refs.tsv     pinned Splice and reference revisions
lean-toolchain, lakefile.toml
daml/stage1/         stripped-down Daml module, Daml Script tests, daml.yaml
SpliceLean/
  Prelude/           Daml built-ins: Decimal (as Rat), Optional, Time, ...
  Ledger/            the ledger model: contracts, actions, transactions,
                     authorization, consistency, reachability
  Stage1/
    TestTokenV1.lean the mirror (cites source lines)
    Ownership.lean   property statement and the definitions only it uses
    Proofs/          proofs, one file per choice as coverage grows
tests/
  Stage1/Transfer.lean   happy-path transfer, `#guard`-based
  Pins.lean              statement and axiom pins (`#guard_msgs`)
scripts/check.sh     the single gate: everything below, in order
```

The Ledger model is shared across stages, and each stage adds a directory.
Splitting into several Lake libraries can wait until two stages coexist.

### Checks (all in `scripts/check.sh`)

Each commit passes `scripts/check.sh` before it lands. Each check enforces one
fixed rule.

| Check | Enforces |
|---|---|
| `lake build` and `lake test` succeed with no warnings except the `sorry` warnings of pending properties | small increments that build |
| **Axiom pin.** `tests/Pins.lean` runs `#print axioms` on each property under `#guard_msgs`. Proved properties show only `propext`, `Classical.choice` and `Quot.sound`; pending ones also show `sorryAx`. | no new axioms; `sorry` only in a stated, unproved property |
| **Statement pin.** `tests/Pins.lean` runs `#check` on each reviewed property and `#print` on each definition it depends on, under `#guard_msgs`. | the maintainer owns the statements: any change shows up as an explicit diff in a commit |
| **Trust surface.** A grep (comments stripped) rejects `axiom`, `sorry` outside the pending list, `native_decide`, `implemented_by`, `extern` and `unsafe`. | no axioms; the mirror is what runs |
| **Citations.** Every top-level declaration in `SpliceLean/Stage*/` other than a proof has a docstring line `Daml: <path>:L<n>`, or `Model:` for code that mirrors no Daml source. | mirror, don't redesign |
| **Daml tests.** `dpm test` in `daml/stage*/` runs the Daml Script tests. | the trimmed Daml code is tested |
| **Lean transfer test.** `tests/Stage1/Transfer.lean` evaluates the happy path with `#guard` and checks that the holding changed owner. It is part of `lake test`. | the property is not vacuous |

The statement pin is a cheaper, Lean-native stand-in for a Comparator
challenge. It pins definitions as well as theorems, which matters because the
review point covers "every definition it depends on". Comparator is worth
evaluating once a property is proved: run `lake comparator` against an
`Ownership.lean` that leaves the proof as `sorry`. `lake check` can run once
per stage end, as an independent re-check.

**CI:** none until the repository has a GitHub remote. Then add one Actions
job that installs elan and dpm and runs `scripts/check.sh`. Extend that job,
don't fan out.

### AGENTS.md (about 60 lines, drafted when this proposal is approved)

1. **Read `docs/EXPERIMENT.md` first. It and `README.md` are the maintainer's.**
2. **The loop for each increment:** mirror one template or choice, extend the
   test, re-run the proofs, then run `scripts/check.sh`, write a journal
   entry, and commit. Never let definitions pile up ahead of the proofs.
3. **Placeholders are for proofs only** (from hex-dev). No stub choices. A
   junk value where Daml fails is a recorded deviation, classified as
   *unreachable by invariant* (with the proof named) or *over-approximation*
   (sound for safety properties, with the effect on each property stated).
4. **Statements are hypotheses** (from hex-dev). If a reviewed statement is
   false, commit the counterexample as a Lean `example` together with a
   journal entry, and stop. Never weaken the statement, and never add an axiom
   or `sorry` to get past it.
5. **Specification quality** (from lean-zip). The ownership statement must
   characterise the choices' behaviour, not restate the authorisation rule.
6. **Proof discipline** (from lean-proof and lean-zip). Work one step at a
   time, hardest case first. Make at most three attempts per approach, each
   one different. Never delete a working theorem. Use recursion rather than
   `for`/`forA` in mirrored code that proofs must unfold.
7. **Journal and deviations.** Journal entries are dated and short: what was
   done, what was hard, what was decided and why. `DEVIATIONS.md` gets an
   entry each time the mirror departs from Daml semantics.
8. **Git.** Use the session branch `agent-<name>/<topic>`. Each commit is one
   coherent step and passes `scripts/check.sh`. Stage files by explicit path.

Plus `.claude/settings.json`, enabling the `lean@leanprover` plugin.

### What is deliberately left out, for now

- Planner/worker issue dispatch, progress files, worktree lanes: there is one
  agent and one stage at a time.
- Layering fences between `Ledger/` and the stage mirrors. Revisit at
  Stage 2, when interfaces make the Ledger model grow.
- Differential random testing between Daml and Lean, Cedar-style. It is the
  strongest guard against a mirror that is wrong in ways the ported tests
  miss. Propose it at the end of Stage 1, once there is a mirror to test.
- Verso documentation, blueprints, benchmarks.

## Maintainer decisions (2026-11-15)

1. **Daml SDK access:** an approval request for `get.digitalasset.com` has
   been raised so the host can be allowed.
2. **Statement pin:** the `#guard_msgs` snapshot is accepted.
3. **Pins:** Splice release `0.10.2`. Also keep Canton, Daml and cf-docs
   checkouts at the matching revisions for reference, and use the Daml-LF
   specification in the Daml repo for reference and intuition. Lean
   `v4.35.0` stands, since no objection was raised.
4. **No Mathlib**, unless a proof needs it and the maintainer agrees.
5. **GitHub remote and CI:** later.
