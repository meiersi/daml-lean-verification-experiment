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

## 2026-11-15 — Stage 1, step 1: stripped-down Daml and ported tests (REVIEW POINT)

- **Done.** `daml/stage1/`: `Splice.Testing.Tokens.TestTokenV1`, a single
  module depending only on daml-stdlib, holding `Token`,
  `TokenTransferOffer` and `TokenRules` with all six transfer choices, plus
  `consumeHoldingAmount`, `transferHoldingView` and the `require` helpers.
  All 14 transfer tests of `TestTransferInstructionV1.daml` are ported, with
  the same names and the same expected failures, and pass under `dpm test`.
  The module header says what was stripped and why, and every inlined piece
  cites its source line.
- **Checked the tests discriminate.** Two mutations of the token (dropping
  the lock check in `consumeHoldingAmount`; making accept create the token
  for the sender) each fail exactly the test that covers them.
- **Decided, awaiting review:**
  1. **Interfaces closed.** `ContractId Holding` becomes
     `HoldingCid = TokenCid | TokenTransferOfferCid`, the two implementations
     in this module. The interface choices become template choices, with the
     interface's controllers and consumption and the implementation's bodies.
  2. **Dropped:** allocations; `meta`/`extraArgs`/`Metadata` (carried
     through, never inspected); the wallet-only `TransferInstructionView` and
     status.
  3. **Kept,** although they do not move holdings:
     `TransferInstruction_Update` (always fails) and
     `TransferFactory_PublicFetch` (nonconsuming, controller `actor`). That
     way every transfer choice is mirrored and nothing has to be argued
     away.
  4. **Test harness.** Direct submissions replace the multi-registry and
     V2-wallet harness. The factory is disclosed to the sender, as the
     registry API does. Balances are computed over both holding templates,
     with expired locks counting as unlocked, as in `checkUnlockedBalance`.
- **Noticed, unconfirmed, for Stage 2.** Closing `Holding` hides a question
  the open world raises. In the original, `consumeHoldingAmount` accepts any
  `ContractId Holding`, checking only the view's owner, instrument and lock.
  A sender could then pass a holding of their *own* template implementing
  `Holding` (signed by the sender alone, view claiming the instrument), and
  the transfer would mint admin-signed `Token`s from it. If so, ownership in
  the brief's sense may survive, since the admin consented through
  `TokenRules`, but supply would not. To confirm against the original
  package in Stage 2.
- **Gate.** `scripts/check.sh` now also fails on Daml compiler warnings.
  `.daml/` is gitignored.
- **Hard.** Only Daml details: inlined types need `deriving Serializable`
  under `--explicit-serializable=yes`, because the API packages build
  without it; and `allocatePartyExact` is a Splice helper, not Daml Script.

## 2026-11-15 — Stage 1, step 2: ledger model; templates with zero choices

- **Decided (maintainer).** The stripped-down Daml and its tests (`089de67`)
  are approved ("proceed").
- **Done.** `SpliceLean/Daml/Prelude.lean` (Party, Time, Decimal as `Rat`).
  `SpliceLean/Ledger.lean`, a generic ledger model after cf-docs: contracts
  (target or *other*), actions (Create, Fetch, Exercise trees), the `Update`
  monad with `create`/`fetch`/`archive`, commands, `exec`, commits and
  `Reachable`. `SpliceLean/Stage1/TestTokenV1.lean`: the inlined types, the
  three templates with signatories, observers and `ensure`, `transferHoldingView`,
  and zero choices besides `Archive`. Tests in `tests/SpliceLeanTests/Stage1.lean`
  run mints, archives and the authorization failures. DEVIATIONS D1 to D7.
- **Decided.** *Commands in, actions out.* A commit is a list of commands. A
  target exercise names only its choice, and the mirrored body produces its
  consequences; an exercise on an *other* contract lists arbitrary
  consequences. Executing the commands checks consistency, conformance and
  authorization and produces the transaction tree, so conformance holds by
  construction and the model is executable. The alternative, a submitted tree
  checked against the bodies, needs decidable equality of action trees, which
  Lean cannot derive for a nested inductive.
- **Decided.** *Authorization is checked in one place per kind of code.*
  Target bodies call `Update.create`/`fetch`/`archive`, which check the
  required authorizers against the body's authorization context. Commands are
  checked in `exec1`. The two follow the same rule (LM "Required authorizers").
- **Learned.** The first draft of a delegation test was wrong, not the model:
  the authorization context of an exercise's consequences is its actors and
  the input contract's signatories, *not* the requesters. A co-requester must
  also be an actor to lend authority to the consequences.
- **Noticed, for the statement.** In TestTokenV1, `TransferInstruction_Accept`
  and `_Reject` do not check `executeBefore`. The API says registries SHOULD
  NOT execute after it (TI:26-30) but does not require it. So the receiver can
  accept after the deadline.

## 2026-11-15 — Stage 1, step 3: ownership statement proposed (REVIEW POINT)

- **Done.** `SpliceLean/Stage1/Ownership.lean`: `Stage1.ownership`, stated
  with `sorry -- pending property`, and its definitions (holdings, nodes with
  their enclosing exercises, the *consent point*, `OnOwnersBehalf`). Prose,
  per-choice rationale and four questions: `docs/stage1-ownership.md`. Lean
  tests evaluate the definitions on a mint and on a delegated archive. The
  Daml Script test `test_finding_acceptAfterExecuteBefore` (new
  `Findings.daml`) confirms that the receiver can accept after the deadline.
- **Decided (proposed).** Consent is located per node, at the innermost
  exercise that runs on the owner's signature without the owner acting. This
  follows cf-docs' authorization context: below an exercise, authority is its
  actors plus the input contract's signatories. The statement is
  choice-agnostic: it names the effects an offer may have, not the choices.
  So it stays the same while the choices are added one at a time.
- **Decided (proposed).** No deadline clause, because it would be false for
  TestTokenV1 (question 2 in the doc).
- **Awaiting review:** the statement and every definition it depends on,
  including the ledger model (`b428f5f`), D7, and the Findings test. Not
  pinned yet; nothing is proved yet.
