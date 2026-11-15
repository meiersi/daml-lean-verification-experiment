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
