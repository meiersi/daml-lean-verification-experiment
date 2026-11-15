# Working on splice-lean

Read [docs/EXPERIMENT.md](docs/EXPERIMENT.md) first. It holds the fixed
rules, the stages and the review points, and it is the maintainer's: agents
never edit it. Neither do agents edit `README.md` (also the maintainer's) or
the pins in `tests/SpliceLeanTests/Pins.lean` without the maintainer's
agreement. Report what should change; don't write it.
[docs/stage0-setup.md](docs/stage0-setup.md) explains why the setup is the
way it is. [docs/references.md](docs/references.md) lists the reference
checkouts (`scripts/fetch-refs.sh`, into `_refs/`).

## The gate

`scripts/check.sh` must be green before every commit. It runs: a warning-free
`lake build`; `lake test` (the transfer tests and the statement/axiom pins);
`scripts/lint.py` (trust surface, citations); and `dpm test` in each
`daml/*/` project. Use `--no-daml` only while iterating, never for a commit.
If `lake` or `dpm` is missing, run it as `bash -l -c '…'`.

## The loop for each increment

1. Mirror **one** template or choice: Daml in `daml/stageN/` (when the stage
   has its own Daml), Lean in `SpliceLean/StageN/`.
2. Extend the Lean transfer test, and the Daml Script tests where relevant.
3. Re-run the proofs for the new choice; definitions never pile up ahead of
   proofs.
4. Run the gate, write a journal entry, and commit.

Stop at every review point in EXPERIMENT.md, and record in the journal what
is awaiting review.

## Mirror, don't redesign

- Every top-level `def`/`abbrev`/`structure`/`inductive`/`class` under
  `SpliceLean/` has a docstring with one source line:
  `Daml: <checkout>/<path>:L<n>[-L<m>]` for mirrored Daml code;
  `Spec: <checkout>/<path>[:L<n>]` for the LF spec or the ledger model;
  `Model: <reason>` for a modelling choice with no source. Paths are relative
  to `_refs/` (for example `splice/token-standard/...`). The gate checks that
  they exist.
- Keep Daml names and shapes: `TokenTransferOffer`, `consumeHoldingAmount`,
  and field names as in Daml. Write Lean-only helpers as short verb–noun
  names, with qualifiers in namespaces.
- Use recursion, not `for`/`forA`/`while`, in code proofs must unfold: Lean
  loops compile to opaque functions.
- **Placeholders are for proofs only.** No stub choices and no
  wrong-but-plausible bodies. Where Daml fails and Lean returns a junk value,
  that is a deviation, classified either as *unreachable by invariant* (name
  the proof) or as *over-approximation* (the mirror reaches more states,
  which is sound for safety properties).
- Every difference from Daml semantics goes into
  [DEVIATIONS.md](DEVIATIONS.md): what, why, and its effect on the properties
  proved so far.

## Properties and proofs

- **The maintainer owns the statements.** Propose a statement together with
  every definition it depends on, then wait for review. Once it is agreed,
  pin it in `Pins.lean`.
- **Statements are hypotheses.** If one turns out false, commit the
  counterexample as a Lean `example`, write a journal entry, and stop. Never
  weaken the statement, and never add an axiom or `sorry` to get past it.
- **Characterise, don't restate.** "A holding is consumed only with its
  signatories' authority" follows from the ledger rules alone. The ownership
  property must say what each choice does on the owner's behalf.
- `sorry` only on a line ending `-- pending property` (a stated, unproved
  property). No `axiom`, `opaque`, `native_decide`, `implemented_by`,
  `extern` or `unsafe`.
- **Proof discipline.** One step at a time, checking diagnostics after each.
  Fix errors in priority order: syntax, types, goals, then lints. Work on the
  hardest case first. Make at most three attempts per approach, each one
  fundamentally different. Never delete a working theorem. Clean up a proof
  once it works. The `lean-proof` skill (the `lean@leanprover` plugin) has
  the details.

## Journal

[JOURNAL.md](JOURNAL.md): short dated entries, newest last, covering what was
done, what was hard, what was decided and why. A decision that rests on a
reference cites the file under `_refs/`. At the end of each stage, look over
the mirror and the proofs and ask whether shared infrastructure would help
(EXPERIMENT.md, "Revisit regularly").

## Git

- Work on the session branch `agent-<name>/<topic>`, never on `main`.
- Each commit is one coherent step, passes the gate, and has a message that
  says what and why. The maintainer reviews commit by commit.
- Stage files by explicit path. `_refs/` and `.lake/` are gitignored.
