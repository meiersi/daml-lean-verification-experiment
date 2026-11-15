# Journal

Short dated entries, newest last: what was done, what was hard, what was
decided and why.

## 2026-11-15 — Stage 0: survey and setup proposal

- **Done.** Read con-leche, hex-dev, lean-zip, leanprover/skills and the
  "Scaling Lean for AI" talk, and read `TestTokenV1.daml` at Splice
  `d4026b5`. Wrote [docs/stage0-setup.md](docs/stage0-setup.md). It is a
  review point, so nothing is built yet.
- **Decided (proposed).** All enforcement goes into one `scripts/check.sh`.
  Statements and axioms are pinned in a `#guard_msgs` test, modelled on
  con-leche's `Axioms.lean`, rather than starting with Comparator. Mirror
  citations are a checked docstring line. There are no dependencies, Mathlib
  included. The heavy process machinery of con-leche and hex-dev is left out:
  it exists for many parallel agents and code bases far larger than this one.
- **Hard.** Nothing technical yet. One blocker: the Daml SDK host
  (`get.digitalasset.com`) is behind a firewall approval.
- **Noticed for Stage 1.** `consumeHoldingAmount` loops with `forA`, so mirror
  it by recursion to keep it unfoldable. An open `TokenTransferOffer` is
  signed by the sender and the admin, not by the receiver, so its accept
  choice is where "on the owner's behalf" has substance.

## 2026-11-15 — Stage 0: maintainer answers; reference checkouts

- **Decided (maintainer).** Pin Splice at release `0.10.2`. Accept the
  `#guard_msgs` statement pin. No Mathlib. CI later. Keep reference
  checkouts of Canton, Daml and cf-docs at the matching revisions.
- **Done.** `scripts/refs.tsv` and `scripts/fetch-refs.sh` (shallow, into
  `_refs/`), described in [docs/references.md](docs/references.md). The
  Stage 1 target files do not differ between 0.10.2 and `d4026b5`, so the
  survey stands. Pinged `get.digitalasset.com`, so its approval request is
  pending for the maintainer.
- **Learned.** The Daml-LF spec is no longer in the Daml repo: in 3.x it
  moved, with the engine, to Canton (`community/daml-lf/spec/`). So there is
  one Daml checkout (3.5.2, the SDK that compiles Splice), not two. cf-docs'
  `ledger-model-detailed.mdx` defines required authorizers and
  well-authorization; the Lean ledger model will follow it and cite it.

## 2026-11-15 — Stage 0: setup built

- **Decided (maintainer).** The amended setup is approved. The firewall now
  allows `get.digitalasset.com` and `release(s).lean-lang.org`.
- **Done.** Toolchains: Lean v4.35.0 (elan), and Daml SDK 3.5.2 (dpm) with
  OpenJDK 21, which Daml Script needs (logged in the sandbox's SETUP.md).
  Repo: `lean-toolchain`, `lakefile.toml` (no dependencies), the test library
  with an empty `Pins.lean`, `scripts/check.sh` and `scripts/lint.py`,
  `AGENTS.md` (`CLAUDE.md` links to it), `.claude/settings.json` (the
  `lean@leanprover` plugin), `DEVIATIONS.md`.
- **Checked the gate catches what it should,** on throwaway files: `axiom`,
  `implemented_by`, an unmarked `sorry`, a missing or malformed citation, a
  cited line past the end of the file, and a linter warning. A marked
  pending `sorry` and prose in comments and strings pass.
- **Learned.** Core Lean has `Rat`, and `grind` handles linear `Rat`
  arithmetic. `decide` does not reduce `Rat` equalities (the gcd is
  well-founded recursion), so tests use `#guard` (evaluation) rather than
  `decide`. That is fine for tests; proofs use `grind`/`simp`.
- **Decided.** Plain Lean files, not the `module` system: at this size, the
  `@[expose]` bookkeeping that con-leche carries buys nothing.
