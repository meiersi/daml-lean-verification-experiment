# daml-lean-verification-experiment

An experiment in proving meaningful properties of a realistic Daml code base:
the token-standard code of [Splice](https://github.com/hyperledger-labs/splice),
mirrored in Lean 4, with the proofs written by AI agents under a maintainer's
review. What we learn about the process matters as much as the theorems.

The first property is **ownership**: an owner's holdings change only with that
owner's consent, given directly or through a contract they signed.
[docs/EXPERIMENT.md](docs/EXPERIMENT.md) describes the method, the rules and
the stages.

## Status

| Stage | Target | Status |
|---|---|---|
| 1 | `TestTokenV1`, interfaces inlined | Done. Proved: ownership, total supply, consent to offers, and that transfers refine an escrow spec (each offer is settled at most once). |
| 2 | `TestTokenV2` through the V1 transfer API | Daml module and Lean mirror done. Escrow spec proposed and awaiting review; not yet proved. |
| 3 | Splice Amulet | Not started. |

Along the way, the experiment found three bugs in Splice's `TestTokenV2`
([docs/upstream-bugs.md](docs/upstream-bugs.md)).

## Layout

- `SpliceLean/`: the Lean model of the Daml ledger (`Ledger`, `LedgerEffect`,
  `LedgerLemmas`), Daml helpers (`Daml/`) and, per stage, the mirrored code
  and its proofs (`Stage1/`, `Stage2/`).
- `tests/`: Lean tests that run a transfer through the mirror, and pins of the
  agreed property statements and the axioms they use.
- `daml/stageN/`: the stripped-down Daml module each stage mirrors, with its
  Daml Script tests.
- `docs/`: the experiment, per-stage write-ups, references and upstream bugs.
- [docs/lf-embedding/](docs/lf-embedding/README.md): a recommendation for
  replacing the hand-written mirror by Lean generated from Daml-LF. An
  initial foray, open for review. A session that takes up that work starts
  at [docs/lf-embedding/START.md](docs/lf-embedding/START.md).
- [JOURNAL.md](JOURNAL.md): what was done, decided and learned, step by step.
- [DEVIATIONS.md](DEVIATIONS.md): every way the Lean mirror differs from Daml
  semantics, and its effect on the properties.
- [AGENTS.md](AGENTS.md): the instructions the agents work under.

## Building

You need [elan](https://github.com/leanprover/elan) (the Lean version is
pinned in `lean-toolchain`) and, for the Daml tests, `dpm` with Daml SDK
3.5.2. The project has no Lean dependencies.

```bash
lake build              # the model and the proofs
lake test               # transfer tests and statement pins
scripts/check.sh        # the full gate: build, tests, lints, Daml Script tests
scripts/fetch-refs.sh   # optional: reference checkouts into _refs/ (see docs/references.md)
```

## License

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). The Daml
code under `daml/` is derived from Splice, which is also licensed under
Apache 2.0.
