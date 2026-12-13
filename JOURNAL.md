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

## 2026-11-15 — Stage 1, step 3b: statement revised after review (REVIEW POINT)

- **Decided (maintainer).**
  1. Ownership is stated as a constraint on state transitions (ACS before,
     transaction, ACS after), not node by node.
  2. The deadline stays out.
  3. D7 is accepted.
  4. The package set is closed: only the target templates, which corresponds
     to choosing a package vetting state. The open-world simulation of other
     templates "does not add value at this point".
  5. Commits have a single requester for now; several come later.
- **Done.** `Ledger.lean`: `OtherContract`, `Contract`, `Cmd.exerciseOther`
  and the mutual recursion are gone. Contracts are `T` itself and
  `Commit.requester` is a single party. `Ownership.lean`: the transition
  statement (balance of `p`'s holdings up to the accepted and rejected
  offers, and payment of the accepted ones to their receivers), with
  `holdingsOf`, `nodes`, `createdTokens` and `settledHolding`.
  `docs/stage1-ownership.md` is rewritten. DEVIATIONS D8 (closed package set)
  and D9 (single requester) are added, D7 is marked accepted, and D4 is
  simplified.
- **Noted.** The closed package set departs from EXPERIMENT.md's "An open
  world" bound. That is the maintainer's call, recorded here; the brief is
  the maintainer's to update.
- **Noted.** With one requester, no root action can create a `Token` for an
  owner other than the admin, because it needs the owner and the admin
  together. Only the admin mints, to itself; tokens reach others by transfer.
  The Lean happy-path test will start that way.
- **Awaiting review:** the revised statement and its definitions.

## 2026-11-15 — Stage 1, step 3c: single-command commits (REVIEW POINT)

- **Decided (maintainer).** Commits have a single root command.
- **Done.** `Commit.cmd : Cmd`. `applyCommit` is `exec1` with the requester
  as authorizer, and returns one root `Action`. The list-level `exec` is
  gone. The statement takes `tx : Action`. DEVIATIONS D10: exact for
  reachable states, since several root commands are the same as consecutive
  single-command commits. Not proved.
- **Awaiting review:** the statement as revised.

## 2026-11-15 — Stage 1, step 3d: balance-change characterisation (REVIEW POINT)

- **Discussed.** The maintainer asked for "a party's balance of an
  instrument does not change in a commit authorized by another party". This
  is false: accepting an offer, in a commit by the receiver, lowers the
  sender's balance if offers count as holdings (`test_transfer_AcceptV1`).
  If only unlocked holdings count, rejecting raises it
  (`test_transfer_RejectV1`). The sender consented by signing the offer.
- **Decided (maintainer).** Match on the choice and give exact equalities: a
  "supply change characterisation" of the choices.
- **Done.** `Stage1.balance_change`: every successful commit changes every
  party's balance of every instrument by `balanceDelta`, defined by cases on
  the command and the choice. Its definitions are `amountOf`, `balance` and
  `balanceDelta`, with the ledger-level clauses now. The multiset statement
  and its helpers are gone. `docs/stage1-ownership.md` lists the planned
  clause for every choice, and the ownership and supply corollaries.
- **Decided (proposed).** Each choice clause is written as "created holdings
  minus consumed holdings", so it reads like the choice body.
- **Awaiting review:** `balance_change`, `balanceDelta` and the planned
  choice clauses.

## 2026-11-15 — Stage 1, step 4: statement agreed and pinned

- **Decided (maintainer).** `balance_change` and the planned choice clauses
  are agreed ("looks good, proceed"). The open question about the
  `Reachable` hypothesis got no separate answer, so the hypothesis stays as
  proposed.
- **Done.** Pinned in `tests/SpliceLeanTests/Pins.lean`: the statement,
  `balanceDelta`, `balance`, `amountOf`, `holdingView?`, and the axiom pin
  (which still shows `sorryAx`). `balanceDelta`'s pin changes with each
  choice clause, as agreed; each change is its own commit.

## 2026-11-15 — Stage 1, step 5: `balance_change` proved, zero choices

- **Done.** `SpliceLean/LedgerLemmas.lean` holds generic facts:
  - `State.WF`: contract ids in the ACS are unique and below `nextId`;
  - `wf_empty`, `wf_add`, `wf_remove`;
  - `sumBy`, a sum over the ACS, with `sumBy_add` and `sumBy_remove`.
  In `Ownership.lean`: `applyCommit_balance` handles one commit by cases on
  the command (create, fetch, archive; exercise is empty); `reachable_wf` is
  WF by induction on `Reachable`; `balance_change` follows from them. The
  axiom pin is now `[propext, Classical.choice, Quot.sound]`.
- **Learned.** The `Reachable` hypothesis is needed after all. Archiving
  removes every ACS entry with that id, so it subtracts exactly one amount
  only if ids are unique. `State.WF` is the invariant that guarantees it.
- **Hard.** Little. Core Lean had all the list lemmas needed, and `grind`
  closed the `Rat` arithmetic. Two reminders: `simp` does not close
  `x = x + 0` over `Rat` by itself, and a theorem named `Reachable.wf` inside
  `namespace Stage1` is not reachable by dot notation on `Ledger.Reachable`.
- **Next.** Choices, one at a time, each with its `balanceDelta` clause (as
  agreed), its proof and tests. Order: `TransferFactory_PublicFetch`,
  `TransferInstruction_Withdraw`, `_Reject`, `_Accept`, `_Update`, then
  `TransferFactory_Transfer` (the hardest, because of `consumeHoldingAmount`)
  and the happy-path transfer test.

## 2026-11-15 — Stage 1, choice 1: `TransferFactory_PublicFetch`

- **Done.** `Choice` now has its first constructor. `Choice.controllers`,
  `.consuming` and `.body` are defined by cases, and an exercise on the wrong
  template fails, as a wrongly typed exercise does in Daml. Also added: the
  `TransferFactoryView` type, the body
  `TokenRules.transferFactory_publicFetch`, the `balanceDelta` clause `0`
  (the agreed one, pin updated) and `exercise_balance`, the per-choice
  lemma that `applyCommit_balance` calls for exercises. `LedgerLemmas` has
  simp lemmas for running `pure`, `>>=` and `fail` in `Update`. Tests: fetch
  by anyone as actor; the actor's authority is required; wrong template.
  `scripts/pins-regen.py` prints what the pinned commands print now. It only
  shows; it never writes the pins.
- **Hard.** Nothing. The proof is one `simp` on the body.

## 2026-11-15 — Stage 1, choice 2: `TransferInstruction_Withdraw`

- **Done.** The result types (`TransferInstructionResult` and its output),
  the body `TokenTransferOffer.transferInstruction_withdraw`, the controllers
  (the sender) and consumption, and the agreed `balanceDelta` clause, written
  as the returned token's amount minus the offer's. The proof uses new
  structural lemmas: `Update.bind_ok`, `pure_ok`, `create_ok`, `fetch_ok` and
  `archive_ok` turn a successful run into equations, so a body proof reads
  like the body. Tests use an offer the admin can create alone, as sender
  and instrument admin.
- **Hard.** Unfolding `bind` and `create` with `simp` gave nested
  `match`/`if` terms that `split` handled badly. The `_ok` lemmas replace
  that.
- **Tooling.** `scripts/pins-regen.py --write` updates the pins' expected
  output. It is only for agreed changes; this one is the agreed Withdraw
  clause.

## 2026-11-15 — Stage 1, choice 3: `TransferInstruction_Reject`

- **Done.** Body, controller (the receiver), the agreed clause (returned
  token minus offer), the proof (the same as Withdraw's), and tests. The
  receiver can reject an offer whose sender, here the admin, submits
  nothing.

## 2026-11-15 — Stage 1, choice 4: `TransferInstruction_Accept`

- **Done.** Body, controller (the receiver), the agreed clause (receiver's
  token minus offer), proof and tests. A Lean test now shows the property's
  substance: in a commit submitted by bob alone, the admin's balance falls by
  the offered amount and bob's rises by it. Another test mirrors the Daml
  finding: accepting after `executeBefore` succeeds.

## 2026-11-15 — Stage 1, choice 5: `TransferInstruction_Update`

- **Done.** Body (always fails, with the same message), controllers (admin
  plus `extraActors`), clause `0`. The proof is that the body cannot
  succeed. Test included.

## 2026-11-15 — Stage 1, choice 6: `TransferFactory_Transfer`; all choices proved

- **Done.** The mirror: `require`, `requireMatchExpected`,
  `assertDeadlineExceeded` and `assertWithinDeadline`; `fetchHoldingView`
  and `archiveHolding` over the closed `HoldingCid`; `consumeInputs` (the
  `forA` loop, by recursion); `consumeHoldingAmount`; and
  `TokenRules.transferFactory_transfer`. The agreed clause `0`. The proof
  goes through one lemma per helper (`*_ok`). The key ones:
  - `consumeInputs_ok`: the sender's balance of the instrument falls by the
    inputs' total;
  - `consumeHoldingAmount_ok`: it falls by exactly the transfer amount.

  **`balance_change` is now proved for every Stage 1 choice**, with no
  `sorry`; its axioms are `[propext, Classical.choice, Quot.sound]`.
- **Done: the happy-path transfer test** the brief asks for. In Lean, the
  admin mints 1000, transfers them to alice, and she accepts. Then the ported
  `test_transfer_AcceptV1`: alice sends bob 10 (offer plus change of 990)
  and bob accepts, so the holding changes owner. Also ported: reject,
  withdraw, self-transfer and every negative test, with the same messages
  (shortened, D11). `checkDelta` confirms `balanceDelta` on each step.
- **Hard.** One trap. In a proof by pattern-matching equations, `obtain ⟨…,
  h, …⟩` does not shadow the arm's own `h`, so a later `Update.bind_ok h`
  silently reused the old hypothesis. Fixed by naming each step `h1`, `h2`
  and so on.
- **Noticed.** `archiveHolding` does not re-check the template, unlike Daml's
  typed `archive`. That is harmless, because it runs only on an id that
  `fetchHoldingView` has just checked. The docstring says so.

## 2026-11-15 — Stage 1 done: the ownership corollary; retrospective (REVIEW POINT)

- **Done.** `Stage1.ownership`, a corollary of `balance_change` plus the
  authorization facts of a successful command (`exec1_create_ok`,
  `exec1_archive_ok`, `exec1_exercise_ok` in `LedgerLemmas`). In a commit by
  `r ≠ p`, `p`'s balance is unchanged, except when `r` accepts `p`'s offer
  to `r`, and then it falls by the offered amount. Proved; its wording
  awaits review, so it is not pinned.
- **Stage 1, against its "done when":**
  - The ported Daml tests pass on the stripped-down module.
  - `balance_change` is proved for all transfer choices, and the ownership
    corollary is proved.
  - The Lean test runs through the transfer: bob accepts and the holding
    changes owner.
- **Retrospective: what worked.**
  1. Commands in, actions out. The model is executable, every ported test
     runs in Lean, and conformance holds by construction.
  2. A per-choice `balanceDelta` clause, agreed up front. The statement grew
     one clause per choice without new review rounds. Each clause reads
     "created minus consumed", like its body.
  3. `_ok` lemmas, one per `Update` primitive and per helper. Each turns a
     successful run into equations, so a body proof follows the body line by
     line (`TransferFactory_Transfer` is about 30 lines).
  4. Maintainer review turned an over-general open-world tree statement into
     a short, exact, checkable equation.
- **What to change before Stage 2.**
  1. **Lift the skeleton into `Ledger`.** `applyCommit_balance`,
     `reachable_wf` and the per-choice dispatch (`exercise_balance`) are
     generic, apart from the clauses. A `Ledger` theorem should say: if every
     body changes a sum by its clause and preserves `WF`, then every commit
     does. Each stage then proves only its body lemmas.
  2. **Move the Daml stdlib helpers** (`require`, `requireMatchExpected`, the
     deadline assertions) and their `_ok` lemmas into
     `SpliceLean/Daml/`, for reuse in later stages.
  3. **Interfaces (Stage 2) reopen `Holding`.** Under D8 (closed package
     set), which packages are vetted decides what "any `Holding`" means. With
     only the token-standard API packages and TestTokenV1 vetted, the
     fake-holding question (journal, Stage 1 step 1) has no attacker
     template. With any further vetted implementation of `Holding`, it does.
     That choice is the maintainer's, and it decides whether supply
     (`balance_change` summed over parties) still holds.
  4. **Single requester (D9)** rules out the Daml tests' two-party mint.
     Lifting it changes `applyCommit` and the ownership corollary, whose
     hypothesis becomes `p ∉ requesters`. `balance_change` itself does not
     mention the requester.
- **Awaiting review:** the end of Stage 1, and the wording of `ownership`.

## 2026-11-15 — `ownership` agreed and pinned

- **Decided (maintainer).** "The ownership theorem is what I was looking
  for." It is pinned (statement and axioms) next to `balance_change`.
- **Asked (maintainer):** is `balance_change` needed to prove it? Not
  strictly, but a direct proof would redo the same per-choice body analysis
  (see the reply in the session; summary in the next entry once decided).

## 2026-11-15 — `ownership` is the property; `balance_change` is its key lemma

- **Decided (maintainer).** Pin the ownership theorem, and call out
  `balance_change` as the key lemma it needs, "essentially the strengthened
  form that we were looking for".
- **Done.** `Pins.lean` pins `ownership`'s statement, its axioms, and every
  Stage 1 definition it names: `balance`, `amountOf`, `holdingView?`, and
  now `transferHoldingView`. The pins of `balance_change` and `balanceDelta`
  are removed, because lemmas are not pinned (the file header now says so)
  and `ownership`'s axiom pin covers them. The header of `Ownership.lean`,
  the docstring of `balance_change` and `docs/stage1-ownership.md` describe
  this structure and why the lemma is needed.
- **Why a strengthened lemma.** `ownership` is about one party and only
  bounds other parties' commits. Proving it needs what each choice does to
  every balance, exactly. This is the "strengthening" EXPERIMENT.md
  anticipated, here across choices rather than across steps of a workflow.

## 2026-11-15 — Total supply, proposed and proved (REVIEW POINT)

- **Asked (maintainer).** Propose and prove a total supply theorem.
- **Done.** `Stage1.total_supply` (`SpliceLean/Stage1/Supply.lean`): the
  supply of an instrument changes only through a root create or archive of a
  holding of it, submitted by the instrument admin, and then by exactly that
  holding's amount. Proved; axioms `[propext, Classical.choice, Quot.sound]`.
  Lean tests check supply along the transfer scenario. Not pinned yet, since
  the statement awaits review.
- **Refactor.** Before this, the key lemma was stated for balances only.
  It is now stated once for any weight `P : Party → InstrumentId → Bool`:
  `weightOf`, `weightDelta`, `applyCommit_weight`, `exercise_weight`, and
  the helper lemmas over `sumBy (weightOf P)`. `balance_change` is derived
  from it, with the same statement, via `balanceDelta_eq_weightDelta`, so
  `ownership` is unchanged. This avoided duplicating six body proofs, and it
  is the infrastructure step the retrospective asked for, within the stage.
  The refactor compiled on the first try, because the proofs never used the
  shape of the balance predicate, only `if … then … else` over it.
- **Hard.** Only small things. `supplyOf` and `weightOf (ofInstrument i)`
  differ in their decidability instance, so `funext` needed a case split on
  `holdingView? t`. And `simp only` cannot see through `ofInstrument`
  without unfolding it.

## 2026-11-15 — `total_supply` agreed and pinned

- **Decided (maintainer).** `total_supply` is agreed as written ("yes").
- **Done.** Pinned: its statement, `supply`, `supplyOf`, and its axioms
  (`[propext, Classical.choice, Quot.sound]`). `holdingView?` and
  `transferHoldingView` are pinned already. The general key lemma
  `applyCommit_weight` is not pinned, like `balance_change`.
- **Stage 1 now has two pinned properties,** `ownership` and
  `total_supply`, both proved. Awaiting the end-of-stage review.

## 2026-11-15 — Consent to offers proposed (REVIEW POINT)

- **Asked (maintainer).** Which properties need reachability? Then: write up
  the consent property as a proposal.
- **Answered.** The current proofs need reachability only for unique ids
  (`reachable_wf`). Genuine needs are: invariants that come from `ensure`
  (non-negative balances, no locked `Token`s, the sender can always withdraw
  an offer); consent across workflows; and cumulative accounting.
- **Done.** `Ledger.Run` (reachability with history) and `Action.nodes`.
  `Stage1.offer_consent`, stated with `sorry -- pending property`, with
  `Creates` and `NamesTransfer`: every active offer was created by a commit
  its sender submitted, naming exactly its transfer.
  `docs/stage1-ownership.md` gives the reasoning, a proof plan and two
  questions (strength; enumerating the two offer-creating commands).

## 2026-11-15 — `offer_consent` agreed and pinned

- **Decided (maintainer).** `offer_consent` as proposed ("OK like this"),
  including the exact transfer and the enumeration of the two
  offer-creating commands in `NamesTransfer`.
- **Done.** Pinned its statement, `Creates`, `NamesTransfer`, and its
  axioms. Those still show `sorryAx`; the proof is next.

## 2026-11-15 — `offer_consent` proved

- **Done.** `offer_consent` is proved; the axiom pin no longer shows
  `sorryAx`. The proof:
  - `step_offer`: by cases on the command and the choice, an offer active
    after a commit was active before, or the commit created it with the
    sender as requester and a command naming its transfer.
  - Helpers: `consumeInputs_lookup` (the input loop only archives) and
    `consumeHoldingAmount_lookup` (it creates no offers).
  - The induction on `Run` is five lines.

  Generic additions to `LedgerLemmas`: `lookup_remove` and `lookup_add`
  (how the ACS lookup changes), `nodesOf_append`, and `exec1_*_run` (the
  state and the transaction of a successful command).
- **Hard.**
  - `lookup` after `filter` was easiest as one exact equation
    (`lookup_filter_ne`, `if cid = cid₀ then none else …`). A one-way lemma
    with a nested induction sent `simp` into a recursion loop.
  - `exec1_exercise_ok` and `exec1_exercise_run` each introduce their own
    contract `t`, which have to be unified by hand.
  - For `Creates` in the factory case, the body's action lists must be kept
    as equations through every `bind_ok`, unlike in the balance proofs.
- **Revisit.** `step_offer` repeats the per-choice destructuring of
  `exercise_weight`. A single per-body lemma returning everything at once
  (state change, actions, created contracts) would serve all three
  properties. Worth doing before Stage 2 adds choices.
- **Stage 1 now has three pinned, proved properties:** `ownership`,
  `total_supply` and `offer_consent`.

## 2026-11-15 — Body lemmas unified; Stage 1 review written (REVIEW POINT)

- **Asked (maintainer).** Add the unified per-body lemmas, then update the
  stage review.
- **Done.** The Stage 1 proofs are split by role:
  - `Holdings.lean`: definitions and weights;
  - `Bodies.lean`: `body_spec`, one lemma per choice body, returning
    everything at once: `WF`, the change of every weight, and where new
    offers come from. With it: `applyCommit_weight` and `reachable_wf`;
  - `Ownership.lean`, `Supply.lean` and `Consent.lean`: the properties.

  The `exercise` case of `step_offer` is now a call to `body_spec` (about
  100 lines replaced by 15), and `exercise_weight` is gone. The `*_lookup`
  helpers moved to `Bodies.lean`. `run_wf` was added. The pins are
  unchanged, so every agreed statement is identical.
- **Done.** `docs/stage1-review.md`: status against "done when", the three
  properties, the proof architecture, deviations, findings, the
  retrospective, before-Stage-2 items and the decisions requested.
- **Hard.** Merging the two proofs of the factory case. The offer part needs
  the action lists and the fresh id from `create_ok`, which the weight part
  had discarded.

## 2026-11-15 — Commands without actors; tighter statements (REVIEW POINT)

- **Asked (maintainer).** Why `total_supply` left the archive actors
  existential, and whether other existentials could say more; then "yes" to
  dropping actors from commands and proposing the revised statements.
- **Found.** The existentials were loose because `Cmd` carried actors, which
  `exec1` only checked set-equal to the controllers (`[admin, admin]` was
  accepted). The Ledger API names no actors in a command
  (`_refs/canton/community/ledger-api-proto/.../v2/commands.proto:L44-L63`),
  and has no fetch command.
- **Done.**
  - `Cmd`: `create | archive cid | exercise cid ch`; `exec1` computes the
    actors (signatories or controllers); "no controllers" for an exercise
    with none (DEVIATIONS.md, D11, message only).
  - `exec1_*_ok` give `subset (controllers) authorizers` directly;
    `exec1_fetch_run` is gone with the command.
  - `ownership`: no `actors`. `total_supply`: the minted or burnt holding is
    one of `i` owned by `i.admin` (new lemmas `signatories_of_view`,
    `view_of_supplyOf`, `admin_owner_of_auth`). `NamesTransfer`: a direct
    create only with sender = admin; the factory's expected admin is the
    instrument admin (`OffersFrom` in `body_spec` now carries it, from the
    factory's two admin checks).
  - Tests: actors dropped from every command; the "actors are not the
    controllers" cases became "missing authorization" (two duplicates
    merged); one new check that the transaction's actors are the controllers.
    56 `#guard`s.
- **Pins.** Updated with `pins-regen --write` in this commit, because the
  gate prints the statements; this is the proposal, not an agreed change.
  If the maintainer rejects it, revert the commit.
- **Awaiting review:** the three revised statements
  (docs/stage1-ownership.md, "Commands without actors").

## 2026-11-15 — `balanceDelta` removed

- **Asked (maintainer).** Why both `balanceDelta` and `weightDelta`; then
  "yes do the cleanup".
- **Why one exact delta is needed.** The body proofs compose steps (binds,
  the recursion in `consumeInputs`); equations add up, the disjunction of
  `ownership` does not. And a body moves several parties' holdings at once,
  so the invariant must cover every weight.
- **Done.** `balanceDelta` was `weightDelta (ownedBy q i)` written out again
  (40 lines), with `balanceDelta_eq_weightDelta` linking them. Both are gone.
  `balance_change` is stated with `weightDelta (ownedBy q i)` and is a
  one-step corollary of `applyCommit_weight`; `ownership`'s proof and the
  tests' `checkDelta` use `weightDelta`. No pin changes.
- **Later (with lifting the skeleton into `Ledger`).** Even `weightDelta` is
  choice-specific. A generic lemma, "weight after = weight before + created −
  consumed, read off the transaction's nodes", would leave each choice to
  say only what its transaction contains.

## 2026-11-15 — Revised statements approved

- **Decided (maintainer).** "revised statements look good so far": the
  statements of `8b362a4` (commands without actors) and their pins stand.
- **Still awaiting review** (docs/stage1-review.md): the end of Stage 1, the
  vetting state for Stage 2, the groundwork before Stage 2, and when to lift
  D9/D10.

## 2026-11-15 — D9/D10 deferred

- **Decided (maintainer).** "we don't need it for any of the planned stages,
  let's push it out": single-requester (D9) and single-command (D10) commits
  stay for all planned stages. Recorded in DEVIATIONS.md and the stage
  review.
- **Still awaiting review:** the end of Stage 1, the vetting state for
  Stage 2, and the groundwork before Stage 2.

## 2026-11-15 — Escrow spec proposed (REVIEW POINT)

- **Asked (maintainer).** Which theorems are good high-level
  characterisations of whether transfers work as expected; then "yes" to
  writing up an abstract escrow spec and a refinement statement, without
  proofs.
- **Done.** `SpliceLean/Stage1/Escrow.lean`:
  - `Escrow.State`: free balances, pending transfers by id, fresh-id
    counter;
  - `Escrow.Step`: instruct, accept, reject, withdraw, mint, burn,
    mintOffer, burnOffer, stutter, each with the party taking it;
  - `abstraction`: tokens → free, offers → pending, `nextId` → counter;
    `abstraction_empty` proved;
  - `refines`, stated with `sorry -- pending property`.
  Prose, consequences, design choices and proof plan:
  `docs/stage1-escrow.md`. Seven `#guard`s check the abstraction along the
  transfer scenario (63 in total).
- **Corrected.** I said earlier that tokens locked but not offers would need
  a place in the abstraction. They cannot exist: `Token`'s `ensure` requires
  `lock = none`.
- **Awaiting review:** the escrow spec, the abstraction, `refines`, and what
  to pin (docs/stage1-escrow.md, "Design choices to review").

## 2026-11-15 — `refines` proved (statement still awaiting review)

- **Asked (maintainer).** "I'm not sure on the ROI of this model, but I
  think it's worth seeing the proof to know better."
- **Done.** `Stage1.refines` proved; axioms `[propext, Classical.choice,
  Quot.sound]`. Not pinned. Pieces and sizes: docs/stage1-escrow.md, "The
  proof, and what it cost". In short, ~75 generic lines in `LedgerLemmas`,
  ~30 in `Bodies` (input-loop lemmas for any weight that counts unlocked
  holdings), ~490 in `Escrow.lean`, of which `step_escrow` is ~310.
- **New invariant.** `reachable_ens`: every active contract satisfies its
  `ensure`. Needed for "free balances are not negative" (`instruct` and
  `burn` need funds).
- **Hard.** Nothing conceptually. Traps:
  - `obtain ⟨-, rfl⟩` on `s' = s` from `require_ok` substituted away the
    outer state `s`, not the intermediate one. Name the intermediate states
    and `subst` them.
  - `{ A with … }` elaborates to a `let`, which `rw` cannot see through;
    write the records out in full.
  - `omega` did not see through `ContractId` (a `Nat` abbreviation) in one
    goal; `Nat.ne_of_lt` did.
- **ROI.** The proof repeats the body destructuring a third time. That is
  the strongest argument so far for lifting the commit skeleton into
  `Ledger` with a generic "created minus consumed" lemma.
- **Awaiting review:** the escrow statement and whether to pin it.

## 2026-11-15 — Corollary: `settle_once`

- **Asked (maintainer).** "Let's derive one corollary."
- **Done.** `Stage1.settle_once`: once an offer has been accepted, rejected
  or withdrawn, no later commit settles it again. Not pinned. New:
  `Ledger.Follows` (zero or more valid commits), `reachable_follows`,
  `Settles`, the spec lemmas `Escrow.Step.nextId_le`/`pending_new`/`settled`,
  `follows_settled`, `settle_run`. Axioms: the standard three.
- **ROI evidence.** ~110 lines. The part about the commits in between is
  ~55 lines on the spec alone, with no body analysis. Only the two endpoints
  read the code (`settle_run`, ~30 lines). Details: docs/stage1-escrow.md,
  "A corollary".
- **Awaiting review:** whether to keep and pin `refines` and `settle_once`.

## 2026-11-15 — `refines` and `settle_once` pinned

- **Decided (maintainer).** "OK, let's pin it": `refines` is the headline
  characterisation of Stage 1, with `settle_once` as a corollary. The three
  earlier properties stay pinned.
- **Pinned** (`pins-regen --write`): `refines` with `Escrow.State`,
  `Escrow.Step`, `credit`, `put`, `drop`, `State.init`, `abstraction`,
  `freeOf`, `transferOf?`, axioms; `settle_once` with `Settles`,
  `Ledger.Follows`, axioms.
- **Next (maintainer).** Replace Stage 2 (interfaces) with allocation
  support in TestTokenV1, to see how it changes the abstraction.

## 2026-11-15 — Stage 2 replaced: allocations

- **Decided (maintainer).** "I want to focus on a different problem next:
  adding allocation support to TestTokenV1. I'd like to see how that impacts
  the abstraction. Please replace the current Stage 2 (interfaces) with the
  one for allocations." I edited `docs/EXPERIMENT.md` at the maintainer's
  explicit request: Stage 2 is now "TestTokenV1 with allocations, interfaces
  inlined"; the stages intro and table follow. The interfaces stage is gone
  from the plan, and with it the vetting question and finding 2 (fake
  holdings) wait until interfaces are added.
- **Found.** In the original `TestTokenV1`, `Allocation_ExecuteTransfer` and
  `Allocation_Cancel` are controlled by `[executor, sender, receiver]`
  together (`_refs/splice/token-standard/splice-api-token-allocation-v1/daml/Splice/Api/Token/AllocationV1.daml`,
  `allocationControllers`). The token's tests submit them with all three as
  `actAs` (`examples/splice-test-token-v1-test/.../TestAllocationHappyV1.daml`
  L62). Single-requester commits (D9) cannot do that, so the earlier "D9/D10
  stay for all planned stages" needs revisiting for Stage 2. In real use
  the executor settles from its own contract, e.g. the trading app's
  `OTCTrade_Settle`, signed by the venue and all traders. Recorded as step 2
  of the new Stage 2, a review point.

## 2026-11-15 — Stage 2 replaced again: TestTokenV2, V1 transfers only

- **Decided (maintainer).** The allocations stage is dropped: with
  executor, sender and receiver jointly controlling execution, "the
  theorems from V1.Allocations won't be very interesting". Instead: "move
  over to TestTokenV2 first and see how the abstraction fares there on
  V1.Transfers only."
- **Done.** `docs/EXPERIMENT.md` edited at the maintainer's request: Stage 2
  is now TestTokenV2 through the V1 transfer API, with its custom
  authorization removed (absorbing the former Stage 3); Amulet becomes
  Stage 3; "four stages" became three.
- **Read so far** (`_refs/splice/token-standard/examples/splice-test-token-v2/`):
  - V1 transfers go through the utils' V1-via-V2 implementations
    (`splice-token-standard-utils/.../Internal/Transfers.daml` L265, L301).
  - The offer is not the holding: instructing locks the amount in a
    separate `Token`, locked until `executeBefore`
    (`TestTokenV2/Transfer.daml`, `createLockedInputs`). Expired locks count
    as unlocked inputs (`Holding.daml`, `fetchAndArchiveUnlockedToken`), so
    "pending" is time-dependent: a likely change to the escrow spec.
  - Minting by offer (`TestTokenV2.daml`, `TokenRules_OfferMint`).
  - The token's V1 transfer tests (`TestTransferInstructionV1.daml`) submit
    as the sender alone: single-requester commits (D9) suffice.
- **Next (review point):** what replaces the custom authorization.

## 2026-11-15 — Decided: V2 authorization replacement; groundwork first

- **Decided (maintainer).** "Yes for authorization and groundwork."
  - Stage 2 keeps TestTokenV2's five transfer-instruction transitions and
    replaces `AccountConfig` with "an account is controlled by its owner
    alone": regular accounts have no provider; each account authorisation
    is its owner acting; the mint account (no owner) stays for minting by
    offer.
  - Before mirroring V2: the groundwork from the Stage 1 review.
- **Plan.** (1) Daml helpers and their lemmas to `SpliceLean/Daml/`;
  (2) a generic effect of `Update` runs in the ledger model (ACS after =
  ACS before + created − consumed, read off the actions), proved once for
  the primitives and for sequencing, and lifted to commits; (3) Stage 1's
  proofs moved onto it, pinned statements unchanged.

## 2026-11-15 — Groundwork done

- **Done.**
  1. `SpliceLean/Daml/Helpers.lean`: `require`, `requireMatchExpected`,
     the deadline assertions, generic, with their `_ok` and `lawful_`
     lemmas.
  2. `SpliceLean/LedgerEffect.lean` (~420 lines, generic): `created` and
     `consumed` read off a transaction's nodes; `Effect s C X s'` (ACS after
     = before + C − ids of X, C fresh and satisfying `ensure`, X consuming
     distinct active-or-created contracts); its consequences (`wf`,
     `sumBy`, `lookup`, `ensure_of_lookup`); composition (`refl`, `add`,
     `remove`, `trans`); `Update.Lawful` with closure lemmas and the
     `lawful` tactic; the per-stage obligation `LawfulChoices`;
     `applyCommit_effect`; `Reachable.wf`, `Run.wf`, `Reachable.ensure`.
  3. Stage 1: `LawfulChoices TestToken Choice` (`Stage1/Lawful.lean`, ~50
     lines, every body by the tactic). `reachable_wf`, `run_wf` and
     `reachable_ens` are now the generic ones. Pins unchanged.
- **Not done (deliberately).** `body_spec` and `step_escrow` still analyse
  the bodies themselves. Moving them onto `Effect` would need, per choice,
  exactly what its transaction creates and consumes. That is the shape
  Stage 2's proofs will take from the start; porting Stage 1 is optional.
- **Hard.** The `lawful` tactic first timed out: `apply lawful_bind` tried
  to unify a `match` with a `bind` by unfolding. Every step now runs
  `with_reducible`, and `intro` must not unfold `Lawful`.
- **For Stage 2, per choice:** lawful (by the tactic), plus a content lemma
  (created and consumed). Every commit-level fact comes from the effect.

## 2026-11-15 — Stage 2, step 2: the stripped-down TestTokenV2 (REVIEW POINT)

- **Done.** `daml/stage2/`: `TestTokenV2.daml` (~450 lines), the V1
  transfer path with interfaces inlined and the authorization model replaced
  by owner-only accounts, as agreed; the token's V1 transfer tests ported
  (14, minus the account-id test); three findings as passing tests. The gate
  runs `dpm test` there too: 18 scripts pass. Review document:
  `docs/stage2-daml.md`.
- **Read along the way.** With owner-only accounts the authorization state
  machine never stops in Init, so every active offer is Authorized and
  `actionAuthorizers`, `availableActions` and `checkActors` are constant or
  always pass (module header).
- **Hard.** The receiver cannot see the sender's locked token. The original
  registry discloses it in the choice context; the tests now disclose it
  explicitly.
- **Findings** (`Findings.daml`):
  1. the factory does not check `executeBefore`;
  2. after `executeBefore` the sender can spend the locked token, leaving
     the offer active but unsettleable;
  3. a mint offer cannot be rejected (and its withdraw controller is the V1
     stub party).
- **Awaiting review:** the module, the authorization replacement as
  written, the ported tests, and the findings.

## 2026-11-15 — Three upstream bugs fixed in the Stage 2 module

- **Decided (maintainer).**
  - "the missing check on executeBefore is a mistake; fix it, and start a
    separate doc to note these bugs to report back to the Splice
    maintainers."
  - "The second finding is also an implementation bug: after expiry the
    locked token should not be touched. Accept is disallowed, but reject
    and withdraw should work and leave the token alone."
  - "mint offers should be rejected. there the offer code should avoid
    creating a holding and thus not trigger the ensures clause."
- **Answered.** Yes, a token with an expired lock can be used: as a
  transfer input (`fetchAndArchiveUnlockedToken`, upstream `Holding.daml`
  L47), and wallets count it as unlocked.
- **Done.**
  - `docs/upstream-bugs.md`, with B1-B3: where, what, expected (the
    maintainer's words), suggested fix, test.
  - The module fixes all three (marked "FIX"). `Findings.daml` tests the
    fixed behaviour (6 scripts). The ported `test_transfer_executeBefore`
    now expects the deadline error (B1). 21 scripts pass.
- **Note.** The bug tests run against the stripped module. A report upstream
  needs a reproduction against the original packages.

## 2026-11-15 — Stage 2: the Lean mirror and its tests

- **Done.** `SpliceLean/Stage2/TestTokenV2.lean`: the reviewed module
  (`a4e2d73`) mirrored whole: types, the three templates, the seven choices,
  the helpers; `forA` loops as recursion; `debitHoldings`'s function argument
  as `InputCheck`. `Stage2/Lawful.lean`: every body lawful, by the tactic
  (~90 lines). `Daml/Helpers.lean`: `require'` (first line of U's message,
  D11). `tests/SpliceLeanTests/Stage2.lean`: 18 `#guard`s, among them the
  happy path (mint by offer, instruct, accept), reject, withdraw, a transfer
  to oneself, negatives, and the three fixes (B1-B3).
- **Groundwork paid off.** With `LedgerEffect`, Stage 2 needed no new
  ledger-level lemmas: lawfulness was one tactic call per helper.
- **Next:** step 3, the V2 escrow spec and abstraction (review point).

## 2026-11-15 — Stage 2, step 3: escrow spec with locks proposed (REVIEW POINT)

- **Done.** `SpliceLean/Stage2/Escrow.lean`: the abstract state (free,
  locked, pending, nextId), 12 steps, the abstraction, and `refines` with
  `sorry -- pending property`. `docs/stage2-escrow.md`: comparison with
  Stage 1, the steps, what can be read off, how each pinned Stage 1
  property translates, design choices, and the expected proof. Three
  `#guard`s check the abstraction on the scenario.
- **How the abstraction fared.** The shape carried over. New: locks as
  their own component (the amount is no longer in the offer); time as a
  step precondition, with expiry recorded per lock (a time-indexed
  abstraction would not chain across commits, D2); minted amounts.
- **Caught while checking the spec against the code.** The V1 controller
  of withdrawing a mint offer is the stub party, and the model lets any
  commit name it as requester. The spec's `cancel` and `expireCancel` allow
  exactly the V1 controllers.
- **Awaiting review:** the spec and abstraction, and how the Stage 1
  properties translate.

## 2026-11-10 - Sidequest: figuring out simple and clear properties

Goal: figure out how to specify the main correctness theorems of a token registry implementation.

Objectives:
- simplicity: leave out details not relevant for a reader to be sure that there's no unwanted behavior
- factoring: split the load across multiple "lenses" where helpful, e.g., owner controls outflows, registry admin controls total supply
- implementation coverage: build properties that work for all token registries; use Amulet, TestTokenV1, and TestTokenV2 as a first target and testbed
- feature coverage: cover the APIs and flows of both token standard v2 and v1, transfers and allocations

Approach:
- use refinement as the main approach to specify correctness
- start with total supply and the following model
  - state: two maps, one for the balances of parties, one for the mints approved for parties to mint
  - transitions:
    - admin direct mints into their own balance
    - admin approves multiple mints for multiple parties
    - party mints part of their mintable balance
  - note:
    - multiple mint approval is required for Amulet: the creation of IssuingMiningRound approves the mints for all coupons associated to that round, the same for creating a batch of
- build formal definition of the model
- stop for my review
- buid high-level, informal proofs for the refinement of
  - use verso (or if appropriate verso-blueprint) to present that
  - use the Daml code from the Splice repo as your orientation point
    - ignore splice-dso-governance, the properties should be provable on splice-amulet alone
- stop for my review

Guidelines:
- aim for simplicity and brevity, so that understanding your output is easy
- in case of questions, ask first before acting

## 2026-12-10 - Sidequest: the supply model, proposed (REVIEW POINT)

- **Done.** `SpliceLean/Sidequest/SupplyModel.lean`: the model as specified
  above. State: `balance` and `mintable`, both `Party → Decimal`. Steps,
  each by one party: `mint` (admin, into its own balance), `approve`
  (admin, a list of `(party, amount)`), `claim` (a party, at most its
  mintable amount). Plus `Reachable` and an `example` showing approve-then-
  claim is reachable. One model per instrument; the admin is a parameter.
- **Decided.** Amounts must be non-negative, nothing more. The actor is part
  of `Step`, so that the lenses can say who may change what. `approve` takes
  a list so that one `IssuingMiningRound`
  (`_refs/splice/daml/splice-amulet/daml/Splice/Round.daml`) or one
  `ProcessRewardsV2_ProcessBatch`
  (`.../Splice/Amulet/RewardAccountingV2.daml`) is one step.
- **Gate.** Lean part green; `dpm test` not run: the sandbox cannot install
  SDK 3.5.2 (403 from the SDK registry). No Daml changed.
- **Questions before the refinement proofs.** Amulet does not refine the model
  as it stands:
  1. *Burns.* Transfers burn fees, and `Amulet_Expire` /
     `LockedAmulet_ExpireAmulet` burn expired holdings (`Splice/Amulet.daml`);
     TestTokenV1/V2 let the admin burn. Add a `burn` step? By whom: the owner,
     or also the admin (expiry)?
  2. *Transfers.* Every transfer moves `balance` between parties, which no
     step allows. Add a supply-preserving `transfer` step, and if so with or
     without an ownership check (that is the owner lens)? Or should the supply
     lens track only the total instead of per-party balances?
  3. *Expired approvals.* Coupons expire (`AppRewardCoupon_DsoExpire` and
     siblings, `RewardCouponV2`'s `expiresAt`), which lowers `mintable`
     without a claim. Add a `revoke` step by the admin?
- **Awaiting review:** the model, and the three questions.

Answer:
- focus the model on total supply only:
  - track only a single minted balance (the total supply) instead of per-party balances
  - allow anybody to burn, as that does not increase the total supply
  - allow anybody to decline a mint
  - what we care about is that the admin is in full control of the supply


## 2026-12-10 - Sidequest: the supply model, revised (REVIEW POINT)

- **Done.** Revised `SpliceLean/Sidequest/SupplyModel.lean` as answered:
  a single `supply` instead of per-party balances; new steps `burn` and
  `decline` (of part of anyone's approved mint), both open to anybody.
  `mint`, `approve` and `claim` are unchanged except that they act on
  `supply`.
- **Decided.** `burn` and `decline` are bounded only below (`0 ≤ a`), not by
  what is there: an upper bound cannot matter for the admin's control of the
  supply, and leaving it out removes a proof obligation from every
  refinement. `supply` and `mintable` can therefore go negative in the model.
  If you would rather keep them non-negative, bound both steps.
- **Gate.** Lean part green; `dpm test` still cannot run here (SDK 3.5.2
  cannot be installed). No Daml changed.
- **Awaiting review:** the revised model. Next, if agreed: the informal
  refinement proofs, in Verso, for TestTokenV1, TestTokenV2 and Amulet.

## 2026-12-10 - Sidequest: the supply model, caps and withdraw (REVIEW POINT)

- **Done.** As answered in review: `burn` is capped by `supply`; `decline`
  is split into `withdraw` (the admin, any party's approved mint) and
  `decline` (a party, its own), both capped by `mintable`. `supply` and
  `mintable` now stay non-negative.
- **Gate.** Lean part green; `dpm test` still cannot run here. No Daml
  changed.
- **Awaiting review:** the model. Next, if agreed: the informal refinement
  proofs, in Verso, for TestTokenV1, TestTokenV2 and Amulet.

## 2026-12-10 - Sidequest: informal refinement proofs (REVIEW POINT)

- **Done.** `docs/supply-refinement/`: a Verso document (its own Lake
  package, so the main package keeps no dependencies) with informal proofs
  that TestTokenV1, TestTokenV2 and Amulet refine the supply model. It shows
  the model's definitions from the Lean source. Build: `cd
  docs/supply-refinement && lake build && lake exe supply-refinement`; HTML
  in `_out/html-multi/`. Plain Verso, not verso-blueprint: the proofs are
  informal, so there is nothing yet to link to Lean statements. The model's
  `State` fields gained docstrings (Verso requires them).
- **Refinement** is: an abstraction from the ACS, and each commit is zero or
  more model steps, each taken by a party acting in the commit. The
  abstraction always counts holdings for `supply`, and *mint rights*
  (contracts that a choice turns into new holdings) for `mintable`.
- **Results.** TestTokenV1 refines the model, with `mint` and `burn` only,
  once its `Holding` interface is closed (upstream, a counterfeit input holding
  raises supply). TestTokenV2 refines it for mint offers; mint allocations are
  claimed by executors, and iterated mint allocations are unbounded mint
  rights. Amulet refines it for owner-claimed rewards, given an invariant on
  round phases; four mechanisms do not fit: validators claiming for users,
  `RewardCoupon_AssignBeneficiaries` (which can also inflate by rounding, at
  most 10⁻⁹ per coupon), the development fund manager, and the DevNet tap.
- **Hard.** Choosing what counts as a mint right in Amulet. V1 coupons only
  get a value when their round starts issuing, so `approve` is
  `AmuletRules_MiningRound_StartIssuing`, and coupon creation by validators
  and users must count zero. That needs the round-phase invariant.
- **Sources.** Two agents surveyed the code
  (`_refs/splice/daml/splice-amulet/`, `_refs/splice/token-standard/`); I
  checked their surprising claims against the code before using them:
  counterfeit inputs (`TestTokenV1.daml` L262), extra legs on iterated
  allocations (`Allocations.daml` L400-L414, `TestTokenV2/Allocation.daml`
  L336-L392), zero fees (`AmuletRules.daml` L1609), coupon ownership checks,
  `AssignBeneficiaries` rounding (`Amulet.daml` L740-L772), the DevNet tap
  (L400) and the development fund (L845, `Amulet.daml` L630-L687).
- **Awaiting review:** the proofs, and which proposed model changes (assign,
  delegate, unbounded approvals, rounding) to adopt, versus reporting the gaps
  as findings in the code.

Add 'assign', but do not add unbounded delegations or mints. Instead make the following assumptions for Amulet:
- not DevNet
- all parties only create ValidatorRight contracts for themselves, which is justified as ValidatorRewards only stem from traffic purchases they create by themselves.
- vetting state is closed, so no fake interfaces (albeit add a TODO to the upstream bugs to get rid of that assumption)

Report findings:
- rounding
- iterated minting allocation should be forbidden
- anything else?

Small nit: the 'Sidequest.' prefix in the verso proofs is confusing for readers.
## 2026-12-10 - Sidequest: assumptions, `assign`, findings (REVIEW POINT)

- **Done.** As answered above:
  - The model gains `assign`: a party passes part of its own mintable amount
    to another. Its namespace is now `Supply` (was `Sidequest.Supply`).
  - The proofs are restated under assumptions A1 (closed vetting), A2 (no
    iterated mint allocations), A3 (not DevNet), A4 (validator rights only
    for oneself). With them, the gaps close except the development fund.
  - Findings: B4 (rounding in `RewardCoupon_AssignBeneficiaries`) and B5
    (iterated mint allocations) in `docs/upstream-bugs.md`, with the TODO to
    drop A1.
- **Decided, to confirm.** *A5: the development fund manager acts for the
  DSO.* The manager is named by the DSO's `AmuletRules` configuration, and
  allocates only from the DSO's pool, so allocating is `approve` and
  withdrawing is `withdraw`. Counting the pool as the manager's `mintable`
  instead would not work: which party is manager follows the config
  schedule, so the abstraction would change with time, between commits.
- **Proposed finding F3.** An Amulet transfer to the DSO is logged as a burn
  (`_refs/splice/daml/splice-amulet/daml/Splice/AmuletRules.daml` L1721), but
  creates a live Amulet that the DSO can spend. Harmless for the model; the
  event log and the ledger disagree on supply. Not added to
  `docs/upstream-bugs.md` until confirmed.
- **Awaiting review:** A5, F3, and the restated proofs.

### 2026-12-10: A5 agreed, F3 recorded as B6

- **Answers.** A5 agreed. F3 "mostly yes": all callers of the transfer with
  DSO authority archive the created Amulet.
- **Checked.** An output to the DSO needs DSO authority (receivers are
  controllers, `AmuletRules.daml` L1077); the ANS callers archive it
  (`Ans.daml` L123, L162).
- **Done.** A5 marked agreed in the Verso document; F3 restated with the
  callers' convention and added to `docs/upstream-bugs.md` as B6 (low
  severity, hardening).

### 2026-12-10: Circle's stablecoin refines the supply model (REVIEW POINT)

- **Asked.** Add the informal supply refinement proof for Circle's stablecoin
  (`circlefin/stablecoin-canton` at `6a5ed81`, in `repos/stablecoin-canton`).
- **Done.** A new chapter in `docs/supply-refinement/`. Mint rights are minter
  allowances of enabled minters. Minting is a `claim` by the minter; allowance
  intents are `approve`/`withdraw` by the admin; burns are `burn` by an
  enabled minter; transfers and allocations are moves (allocations with the
  mint or burn account are refused, so B5 does not apply). The admin's root
  actions, direct `Preapproval_Mint` and single settlements are its `mint`s.
- **Decided, to confirm.** *A6: Circle's role holders act for the admin.*
  Allowances change only through intents signed with the keys of the owner,
  master minter and minter controllers, carried by any allowed relayer. A
  minter controller can raise its minter's allowance without bound, so supply
  control rests on these keys, as on EVM USDC.
- **Checked.** A1 is not needed: inputs are fetched as
  `CircleStablecoinHolding`. The vendored `splice-token-standard-utils-2.0.0`
  batch code is identical to Splice 0.10.2's (`UA` L368-L466).
- **No new findings.** The two hazards Circle documents (duplicate minter
  states, the `TotalSupply` counter bypassed by direct mints) need the admin.
- **Proposal.** Add `stablecoin-canton` to `scripts/refs.tsv` so the
  citations resolve under `_refs/`; not done, as it changes the setup.
- **Awaiting review:** A6 and the Circle chapter.

### 2026-12-10: the DA registry refines the supply model (REVIEW POINT)

- **Asked.** Add the informal supply refinement proof for the DA registry
  (`repos/da-registry`, `DACH-NY/canton-network-apps` at `4b0ba44`).
- **Done.** A new chapter in `docs/supply-refinement/`. The admin is the
  registrar. Mint rights are `MintOffer`s (for the holder) and mint-account
  V2 allocations (for the executors). Accepting an offer is a `claim`;
  rejecting it a `decline`; offering, cancelling and the registrar's mint
  allocations are `approve`/`withdraw`. Burns are `burn`; everything else,
  through `collapseAction` or `settleAllocationV2`, is a move. Mint
  allocations cannot iterate, so B5 does not apply. No new assumption beyond
  A1.
- **Proposed finding F4.** Batch settlement in the Splice utils runs
  `Allocation_Settle` on any allocation with the admin's authority, without
  checking the template; used by TestTokenV2, Amulet
  (`ExternalPartyAmuletRules.daml` L181) and the DA registry. Circle checks
  the template. Safe under A1, and in Canton the admin's participants must
  vet the package. Recorded in the A1 TODO of `docs/upstream-bugs.md`; A1's
  text now says the admin's vetting is what makes it hold.
- **Method.** A subagent inventoried every holding create and archive; I
  checked the mint, burn, allocation and batch claims against the code.
- **Awaiting review:** the DA registry chapter and F4.

### 2026-12-13: recommendation for embedding Daml-LF in Lean (REVIEW POINT)

- **Asked.** Investigate options for embedding Daml-LF in Lean (failure monad
  or junk values, source changes and proof maintenance, `vcgen`, the standard
  library, the level in damlc to generate from, the shape of specs), and
  package the recommendation for sharing.
- **Done.** `docs/lf-embedding/`: `README.md` is the brief recommendation,
  `background.md` the options and facts behind it, `poc/VcgenPoc.lean` a
  standalone Lean check (failure monad `ExceptT Err Option`,
  `partial_fixpoint`, a supply-style triple proved with `vcgen`). The PoC is
  outside the `SpliceLean` library and the gate.
- **Recommended.** Generate a shallow embedding from the LF in the DAR into a
  failure monad; `Update` as a transformer stack with `vcgen`; three layers of
  specs; proofs regenerated in place with tracked proof debt; fidelity by
  differential testing.
- **Method.** Two subagents (Daml-LF facts from the `canton` and `daml`
  checkouts; prior art on the web); I checked the Lean claims against the
  4.35 sources and by running the PoC. `background.md` lists what was not
  verified.
- **README.** Linked from the Layout section, at the maintainer's request.
- **Awaiting review:** the recommendation.

### 2026-12-13: choice specs over templates; upgrades in the ledger model (REVIEW POINT)

- **Asked (maintainer).** Specs over interface views are too coarse to reason
  about internal state. Use the templates of the package that defines the
  choice, keep the ledger state as untyped LF values in the reachability
  definition, and prove that the newest form of a template faithfully
  represents all values that can occur.
- **Assessment.** It has merit and replaces the interface-view proposal. The
  engine stores contracts as untyped values in normal form (no trailing
  `None`s) and converts them on fetch
  (`canton/community/daml-lf/interpreter/.../speedy/ValueTranslator.scala`
  L186-L234), so an old contract and a new one with `None` in the new fields
  are the same stored value. The untyped state is therefore the faithful
  model, and the reachability definition no longer changes per release.
- **Structure** (`docs/lf-embedding/background.md`, section 3): untyped state;
  each version verified in its own types through generated `encode`/`decode`;
  generated `upcast` lemmas give "every reachable contract decodes at the
  newest version", so invariants and abstraction functions are written over
  the newest templates; old versions connect through `upcast`. A new version
  costs two compatibility obligations (metadata, conservative abstraction).
- **Not examined:** choice arguments and results, variants, the version
  chosen at interface exercises. Listed in the document. Nothing is
  formalised yet.
- **Awaiting review:** the revised sections 3 and 6 and README points 5 to 7.

### 2026-12-13: file layout and freezing a released version

- **Asked (maintainer).** Present the options, and a recommendation, for the
  layout of the spec files and for how hand-owned spec and proof files are
  snapshotted at a release, which the document had left open.
- **Done.** New subsection "File layout, and what is frozen at a release" in
  `docs/lf-embedding/background.md`, section 3, and a sentence in README
  point 6. Recommended: summaries in one file per Daml module beside the
  generated one; a fixed `Dev/` working copy, copied by a script to a
  versioned directory at release. A git tag plus Lake dependency does not
  work: two versions of a package share module names.
- **Awaiting review:** the layout recommendation.

### 2026-12-13: separation logic for choice specs, for and against

- **Asked (maintainer).** What speaks for and against separation logic for
  formulating the specs.
- **Done.** Subsection "Separation logic, for and against" in
  `docs/lf-embedding/background.md`, section 6. Main point against: owning a
  resource is not Daml's notion of permission, so the frame rule is unsound
  for a callee with borrowed authority (F4) unless footprints are indexed by
  authority. Assessment: keep effect summaries as the statement, consider
  separation logic as a proof technique only.

### 2026-12-13: the steps, restructured into phases (REVIEW POINT)

- **Asked (maintainer).** The first steps lacked an iteration on a much
  smaller model that test-drives the whole pipeline before scale, and they
  mixed building the generator and the first proofs with fitting in
  upgrades. Restructure them incrementally, for a less experienced engineer;
  an example from cf-docs or the Daml repo may serve.
- **Done.** `docs/lf-embedding/plan.md`: five phases, one new difficulty
  each. Phase 1 takes `SimpleAsset` (the ledger-model documentation's
  example, `daml/sdk/docs/source/overview/explanations/ledger-model/daml/`,
  shown in cf-docs' ledger-model pages) through the whole pipeline; phase 2
  adds `SimpleDvP`; phase 3 fits in upgrades on `SimpleAsset`, following
  cf-docs' "Writing your first upgrade"; phase 4 is scale; phase 5 Amulet.
  The README's first steps and section 7 of the background now point there.
- **Decided on the way.** Upgrades come before scale, because they change
  the ledger model and that is cheapest while the model is small. In each
  phase the target Lean is written by hand before the generator produces it.
- **Awaiting review:** the plan.

### 2026-12-13: status of the models; what to take along from this repository (REVIEW POINT)

- **Asked (maintainer).** Qualify the status of the supply and ownership
  models and incorporate the high-level ownership model from its branch;
  qualify which pieces of the earlier forays in this repository to build on,
  since they may confuse more than help; turn that into advice that makes it
  easy to start an agent on the work.
- **Done.**
  - `SpliceLean/Sidequest/OwnershipModel.lean` copied from
    `doris/ownership-model` at `9c902f7` (its header now names that branch
    for the detailed model), imported in `SpliceLean.lean`. The detailed
    model stays on the branch. Rebasing that branch onto this one will
    conflict once, where the file is first added; take the branch's version.
  - `docs/lf-embedding/plan.md`: a table of what in this repository to take
    along, to use as a checklist, or to leave; the two models as given
    statements that the small examples test; the working rules that carry
    over; a brief to start an agent on phase 1. Steps 1.2, 1.4, 2.3, 3.5 and
    4.1 changed accordingly: a new ledger model instead of a port of
    `Ledger.lean`, refinement of the two models as the properties, Splice's
    released TestTokenV1 instead of the stripped-down copy.
  - `docs/lf-embedding/README.md`: the status of the two models.
- **Recommended.** Do the delivery in a fresh repository, taking along only
  the recommendation and the two models.
- **Awaiting review:** the take-along table and the recommendation of a
  fresh repository.
## 2026-12-13 - Sidequest: the ownership model, proposed (REVIEW POINT)

- **Asked.** An ownership model patterned after the supply model: the
  "owner controls outflows" lens of the 2026-11-10 entry.
- **Done.** `SpliceLean/Sidequest/OwnershipModel.lean`, namespace
  `Ownership`. State: `balance p` (all of `p`'s holdings, locked or not) and
  `allowance o r` (what owner `o` agreed may move to receiver `r`). Steps:
  `credit` (anybody, any party), `debit` (a party, its own balance), `grant`
  (an owner, to a receiver), `drop` (anybody, part of an allowance),
  `settle` (anybody, a list of legs within allowances), `seize` (the admin,
  any balance). Plus `Reachable` and a non-vacuity `example`.
- **What it is meant to make obvious.** In a step by `q`, a balance `p ≠ q`
  falls only by `settle`, which spends `p`'s allowances and credits the
  receivers `p` named, or by `seize`, if `q` is the admin.
- **Decided, to confirm.**
  1. *Inflows are free.* `credit` is open to anybody: who may create value is
     the supply lens's question. The receiver is still protected for the
     owner: `settle` credits exactly the named receiver, so a move to anyone
     else would need that receiver's own `debit`.
  2. *`seize`* is needed: Amulet's DSO expires dust holdings, locked or not
     (`_refs/splice/daml/splice-amulet/daml/Splice/Amulet.daml` L173, L263),
     and the DA registry's registrar force-transfers to itself
     (`Holding_ForceTransfer`, `repos/da-registry`, `H/Holding.daml` L74).
     A registry without such powers refines the model without `seize`.
  3. *`settle` takes a list,* like `approve`: V2 allocations lock only an
     account's net debit (`netAllocationCreditAmounts`,
     `_refs/splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Allocations.daml`
     L174-L195), so a batch may be unsettleable leg by leg. Caps are stated
     on the result: allowances and balances non-negative after all legs.
  4. *No locks, no executors.* Locks restrict the owner, not outflows, so
     the model lets an owner spend what it granted. An allowance fixes owner,
     receiver and amount, not who settles it, nor deadlines.
- **Open questions.**
  1. *Conditional consent.* A DvP allocation consents to "send 10 to `r` if
     the batch also pays me". The model's allowances are unconditional, so it
     does not show settlement atomicity. Keep it so (simpler; atomicity is a
     trade-level lens), or make allowances bundles of legs that settle
     together (needs ids)?
  2. *Who may `drop`?* Anybody, since dropping never lowers a balance. Or
     split as in the supply model (owner, receiver, admin)?
  3. *A stated property.* The sentence above as a Lean theorem over `Step`
     (no proof obligation for refinements, just a reading aid)?
- **Gate.** `scripts/check.sh --no-daml` green; `dpm test` still cannot run
  here. No Daml changed.
- **Awaiting review:** the model and the questions. Next, if agreed: the
  informal refinement proofs, as for supply.

### 2026-12-13: the ownership model, revised (REVIEW POINT)

- **Review** (commit `9e96fa1`, comments in the model): rename `debit` to
  `burn` and `grant` to `offer`; only the admin, the owner or the receiver
  may cancel an offer (`cancelOffer`); replace `settle` by settlements with
  an id, to which owners allocate funds for the settlement's executors, with
  steps allocate, settle and cancel.
- **Done.** `SpliceLean/Sidequest/OwnershipModel.lean`:
  - `Settlement` mirrors V2's `SettlementInfo`: executors and id
    (`_refs/splice/token-standard/splice-api-token-allocation-v2/daml/Splice/Api/Token/AllocationV2.daml`
    L38-L51). A V1 settlement is one with a single executor.
  - State: `balance`, `offered (o, r)` (was `allowance o r`) and
    `allocated (i, o)`. One helper `credit` for all three maps (replaces
    `credit2`).
  - Steps: `credit`, `burn`, `offer`, `accept`, `cancelOffer`, `allocate`,
    `settle`, `cancelAllocation`, `seize`. `cancelOffer` and
    `cancelAllocation` say who may take them; `settle` is an executor's.
  - The example now runs allocate-then-settle.
- **Decided, to confirm.**
  1. *`accept` is new.* Removing `settle` removed the only way an offer is
     taken up, so the receiver now accepts it, within the offer and the
     owner's balance.
  2. *An allocation fixes no receivers.* The executors choose the receivers
     when they settle, as the comment reads ("funds to be used for
     settlement by executors"). This also covers V2 iterations, where the
     executors add legs within the funding
     (`_refs/splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Allocations.daml`
     L400-L414). Fixing receivers per allocation would be the stronger
     alternative.
  3. *`cancelAllocation`* is open to the admin, the owner (withdraw) and any
     executor (cancel), mirroring `cancelOffer`.
  4. *`settle`* still takes a list of legs, now all of one settlement, since
     allocations lock only net debits.
- **Gate.** `scripts/check.sh --no-daml` green; `dpm test` still cannot run
  here. No Daml changed.
- **Awaiting review:** the revised model, and the four points above.

### 2026-12-13: the ownership model as core plus four mechanisms (REVIEW POINT)

- **Asked.** Separate models for preapprovals, transfer offers, fixed
  settlement and iterated settlement. Constraints: DvP holds only within one
  registry; V1 allocations are not needed to receive; keep it simple and
  intuitive.
- **Done.** `SpliceLean/Sidequest/OwnershipModel.lean`, restructured:
  - *One model per registry*, not per instrument: balances are keyed by
    party and instrument, so a fixed settlement can swap instruments of the
    same registry atomically. Instruments are ids; the admin is the model's.
  - *A core and four mechanisms*, each its own step relation, joined by
    `Step`: `CoreStep` (`mint`, `burn`, `seize`), `PreapprovalStep`
    (`preapprove`, `cancel`, `transfer`), `OfferStep` (`offer`, `accept`,
    `cancel`), `FixedStep` (`allocate`, `cancel`, `settle`) and
    `IteratedStep` (`fund`, `cancel`, `settle`). Each touches only the
    balances and its own field of `State`.
  - *Fixed settlement* mirrors V1: an allocation is one exact `Leg` of a
    settlement
    (`_refs/splice/token-standard/splice-api-token-allocation-v1/daml/Splice/Api/Token/AllocationV1.daml`
    L52-L69), allocated by its sender only; an executor settles a set of
    allocated legs of one settlement exactly and together.
  - *Iterated settlement* is the previous `allocated`: funding per
    settlement, owner and instrument, from which executors move amounts to
    receivers they choose, repeatedly.
  - The example is now a DvP: alice's USD for bob's GLD, settled by carol.
- **Decided, to confirm.**
  1. `mint` stays open to anybody (the supply lens restricts it). So in this
     lens a preapproval protects nothing for the receiver yet; it documents
     how the owner's direct transfers work. Restricting `mint` would make it
     an inflow guarantee, at the cost of re-deriving supply here.
  2. Preapprovals are per receiver and instrument, with no provider or
     expiry; the receiver or the admin cancels them.
  3. Iterated funding has no receiver sides: V2's netting is the executors'
     choice of legs within the funding.
- **Gate.** `scripts/check.sh --no-daml` green; `dpm test` still cannot run
  here. No Daml changed.
- **Awaiting review:** the restructured model and the three points above.

### 2026-12-13: ownership model with labelled steps and one allocation mechanism (REVIEW POINT)

- **Review** (commit `659001c`, plus chat): rename the step relations
  (`MintBurnStep`, allocations); Amulet's preapprovals have a provider who
  may also cancel; label transitions with the transfer legs they make; fixed
  and iterated allocations settle together in one batch, and only V1's
  single-leg execution is separate; iterated settlement should carry the
  actual legs and net them; drop expiry uniformly; and: how are the core
  balances connected to the mechanisms?
- **Done.** `SpliceLean/Sidequest/OwnershipModel.lean`:
  - *Labels.* Every step is labelled with its `Leg`s. `Step` is the only
    place balances change: a `MechanismStep` (which keeps balances), then
    the legs, checked non-negative afterwards. That is the connection asked
    about: mechanisms decide which legs may happen; legs change balances.
  - *Accounts.* Legs run between `Account`s: a party's, the mint account or
    the burn account, as in V2
    (`_refs/splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Events.daml`
    L53-L57). Anybody may send from the mint account (`SendsFrom`), so mint
    offers, mint allocations and minting through a preapproval need no
    special cases.
  - *Mint and burn* (`MintBurnStep`): `mint` (to oneself), `burn` (one's
    own), `seize` (the admin, to the burn account or itself).
  - *Preapprovals* gain a provider, who may cancel
    (`_refs/splice/daml/splice-amulet/daml/Splice/AmuletRules.daml` L2164).
  - *Allocations* (`AllocationStep`), one mechanism: an `Allocation`
    authorizes legs of which its authorizer is a side, plus optional
    iteration funding (V2 `AllocationSpecification`). `settle` takes a batch
    of `Settled` allocations (V2 `FinalizedAllocation`): it makes exactly
    their legs plus extra legs, each sender side allocated; receiver sides
    need not be allocated (receipt is implicit in V1, see `upcast` at
    `_refs/splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Allocations.daml`
    L529). Balances are checked after all legs, so they net. `executeV1`
    makes the single leg of one sender's fixed allocation.
  - No expiry anywhere.
- **Why `mint` need not repeat the supply rules** (question in chat). Who
  may mint stays open; only *where* a mint lands is fixed: to the minter
  itself, or through a mechanism the receiver agreed to (offer, preapproval)
  or to a settlement. Restricting who mints is what would repeat the supply
  model (mint rights). My earlier claim was wrong.
- **Decided, to confirm.**
  1. *Iteration bound.* Per instrument, what the authorizer sends net in a
     settlement, plus the funding carried forward, is at most the net
     sending of its declared legs (if positive) plus its current funding:
     the executors spend and carry what was reserved, and incoming amounts
     of the same settlement. To be checked against the implementations.
  2. *Receiving.* A balance rises only by one's own mint, an accepted offer,
     a preapproval, or a settlement leg. Settlement legs need no receipt
     allocation, so settlements can credit anybody.
  3. *V1 execution* is the executor's step; Daml also needs the sender's and
     receiver's authority (`allocationControllers`,
     `_refs/splice/token-standard/splice-api-token-allocation-v1/daml/Splice/Api/Token/AllocationV1.daml`
     L100-L102), which the model does not require.
  4. Allocations are cancelled by the admin, the authorizer or an executor.
- **Not yet exercised:** the example is a DvP of two fixed allocations;
  there is no example of an iterated settlement or of netting.
- **Gate.** `scripts/check.sh --no-daml` green; `dpm test` still cannot run
  here. No Daml changed.
- **Awaiting review:** the restructured model and the four points above.

### 2026-12-13: a high-level ownership model; the previous one becomes the detailed model (REVIEW POINT)

- **Review.** The model had become too complex for a first explanation;
  keep it as the "detailed ownership model", a second refinement level, and
  build a high-level "ownership model". Simplifications: an allocation is a
  delegation of control over funds to the executors, in the context of
  settlement `i`; anybody may credit.
- **Done.**
  - `SpliceLean/Sidequest/DetailedOwnershipModel.lean`: the previous model,
    unchanged except for its name, its namespace (`DetailedOwnership`) and
    its header.
  - `SpliceLean/Sidequest/OwnershipModel.lean`, new, in the supply model's
    shape: one model per instrument. State: `balance p` and
    `delegated (i, o)`. Steps: `credit` (anybody, anyone), `debit` (one's
    own), `delegate` (an owner, to settlement `i`), `spend` (an executor of
    `i`, within the delegation), `undelegate` (admin, owner or executor),
    `seize` (the admin).
- **Decided, to confirm.**
  1. *Per instrument,* like the supply model: without DvP, nothing in the
     high-level model needs several instruments. The detailed model stays
     per registry, and refines this one instrument by instrument.
  2. *Offers are delegations too:* to a settlement whose only executor is
     the receiver. That loses "only to the receiver", which is harmless for
     the owner: it already gave the receiver control.
  3. *Preapprovals disappear:* with free credits, a preapproved transfer is
     the owner's `debit` plus a `credit`.
  4. *`spend` only debits;* the executor then credits whomever, freely.
- **Next, if agreed:** the refinement from the detailed model to this one
  (delegated = what an owner's allocations and offers can still move), then
  the registries against the detailed model.
- **Gate.** `scripts/check.sh --no-daml` green; `dpm test` still cannot run
  here. No Daml changed.
- **Awaiting review:** the high-level model and the four points above.

### 2026-12-13: the high-level ownership model, commented; seizure as a parameter (REVIEW POINT)

- **Review** (commit `0d0773d`, plus chat): allocation names for the
  delegation steps, "with a grain of salt: perhaps the delegation option is
  the better one"; how does an Amulet transfer with coupons, several
  receivers and change refine the model; make visible in the refinement
  theorem whether seizure is allowed; add brief inline comments so that
  each step reads on its own.
- **Done** in `SpliceLean/Sidequest/OwnershipModel.lean`:
  - Kept the delegation names `delegate`, `spend`, `undelegate`; each
    step's comment now names the token-standard actions it stands for
    (allocations, offers, settlement, withdraw, cancel, reject, expire).
  - Every step's docstring has a "For example" line.
  - `Step` and `Reachable` take `seizure : Bool`; `seize` needs
    `seizure = true`. A refinement theorem for a registry without seizure
    (TestTokenV1, Circle's stablecoin, as far as the supply proofs went) is
    then stated against `Step admin false`.
  - The Amulet question is answered on `debit`: a transfer by `p` with
    coupons `c` and outputs `oₖ` to `rₖ` is `credit p c`, `debit p (Σ oₖ)`,
    then `credit rₖ oₖ`. Inputs and change are `p`'s on both sides of the
    commit, so they cancel; the credit comes first so that the debit is
    covered.
- **Gate.** `scripts/check.sh --no-daml` green; `dpm test` still cannot run
  here. No Daml changed.
- **Awaiting review:** the comments, the `seizure` parameter, and the
  names.

### 2026-12-13: ownership model steps by several parties; seizure parameter undone (REVIEW POINT)

- **Review** (commit `9c697be`): undo the `seizure` parameter (better in a
  lower-level model or handled in the refinement); use the brief
  "…; e.g., …" style for step comments; steps need several acting parties,
  as a settlement's executors act jointly.
- **Done** in `SpliceLean/Sidequest/OwnershipModel.lean`:
  - `seizure` removed; `seize` is an ordinary step again.
  - Step comments shortened to one sentence with examples each.
  - `Step admin s ps s'` is taken by a list of parties `ps` acting
    together. `debit`, `delegate` need the owner in `ps`; `seize` the admin;
    `spend` all executors (`Executes ps i`: at least one executor, all in
    `ps`, as V2 requires non-empty executors,
    `_refs/splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Allocations.daml`
    L210-L212); `undelegate` the admin, the owner, or all executors.
  - The example's settlement has two executors, carol and dave.
- **For the refinement.** The acting parties of a commit become its
  submitters (`actAs`). Under D9 (single requester, DEVIATIONS.md) the Lean
  ledger model has one, so there joint executors can only be a single
  executor; the informal proofs can use upstream's multi-party submissions.
- **Gate.** `scripts/check.sh --no-daml` green; `dpm test` still cannot run
  here. No Daml changed.
- **Awaiting review:** the multi-party steps.

### 2026-12-13: the detailed ownership model marked as a draft

- **Asked.** Share the state with collaborators; qualify the detailed model
  so it stays a starting point without confusing readers.
- **Done.** `SpliceLean/Sidequest/DetailedOwnershipModel.lean`: titled
  "DRAFT: a starting point, not agreed", with a status paragraph (read the
  high-level model first; nothing proved; not the specification) and TODOs
  for the known gaps: single-party steps versus joint executors, the
  refinement to the high-level model, where `seize` belongs, anybody acting
  for the mint account, the preapproval provider's signature, who may
  cancel an allocation, the unchecked iteration bound, receipt allocations,
  V1 execution's three controllers, and the missing iterated and netting
  examples. `OwnershipModel.lean` now calls the detailed model a draft. No
  definitions changed.
- **Gate.** `scripts/check.sh --no-daml` green; `dpm test` still cannot run
  here. No Daml changed.

### 2026-12-13: ownership branch rebased onto the embedding plan

- **Asked (maintainer).** Rebase `doris/ownership-model` so that one branch
  holds the embedding recommendation and the latest ownership models.
- **Done.** Rebased onto `doris/lf-embedding-plan` (`main` plus the commit
  that qualifies the models). One conflict, at the commit that first adds
  `OwnershipModel.lean`: took this branch's version; journal entries kept in
  both orders of arrival, so the ownership entries follow the embedding
  ones. `SpliceLean/Sidequest/` is identical to the branch before the
  rebase. The note in the entry above about the detailed model staying on a
  branch no longer applies: `plan.md` now names the file.

### 2026-12-13: an entry point, the long-term goal, and a setup phase (REVIEW POINT)

- **Asked (maintainer).** A single entry point to point a new session at; the
  long-term goal stated clearly enough that an agent works towards it; a
  setup phase for the repository with a minimal set of rules of engagement.
- **Done.** In `docs/lf-embedding/`:
  - `START.md`: the entry point. The long-term goal and what reaching it
    means, the two questions to judge decisions by, what exists, what to do
    next, how to report.
  - `AGENTS.template.md`: the rules for the new repository (the loop, who
    owns what, definitions and proofs, the ledger model's assumptions, the
    gate, the journal, when to stop), to be installed as its `AGENTS.md`.
  - `plan.md`: a new phase 0 (contents, rules, tools, gate); the working
    rules and the phase 1 brief moved to the two files above.
  - `README.md` here and at the top level link to `START.md`.
- **Awaiting review:** `START.md` and the rules template.

### 2026-12-13: repository name, the engine as reference, and the ledger-model check (REVIEW POINT)

- **Asked (maintainer).** The agent chooses the new repository's name, for
  the long-term goal, and runs in the same multi-repository workspace. Add a
  consistency check: the reachability definition yields ledgers that are
  well-formed by the ledger model, for which the Lean model in the
  `dar-distribution-design` repository should serve; check its suitability.
  The engine in Canton is the guide for semantics, the LF reference an
  inspiration.
- **Suitability.** Suitable. `lean/LedgerModel/Basis` and `Validation`
  (about 1,400 lines, Lean 4.36, no `sorry`) formalise the detailed ledger
  model: untyped `Value`s, nodes as Canton records them, commits with
  several requesters, validity for a set of parties, and an inductive
  validity proved equivalent, which is the natural proof target. To adjust:
  well-formedness compares template ids and arguments exactly, which
  upgrades break (phase 3). To add: decidable equality on `Value`. The
  repository is private and has no licence.
- **Done.** In `docs/lf-embedding/`: `plan.md` has the naming step 0.1, the
  ledger model among the things to take along, a new step 1.4 (every
  reachable ledger is valid; later steps renumbered), transactions
  represented with `LedgerModel`'s types from step 1.2, and the adjusted
  well-formedness in step 3.3. The engine is named as the reference in the
  plan, `START.md`, the rules template and README point 8;
  `background.md` has a new section 7 on both checks.
- **Awaiting review:** step 1.4 and the suitability assessment.

### 2026-12-13: last pass over the embedding plan before the work starts (REVIEW POINT)

- **Asked (maintainer).** One last pass to maximise the success of the new
  work. Decisions: the ownership model is agreed as of `0ba14e7`; the new
  repository is Apache 2.0 and may hold a copy of the ledger model; setting
  up a JDK, Lean and `dpm` is part of the setup steps, and the agent asks
  and waits for permission before downloading a release; the Canton
  reference is `canton-private` at
  `3965e3f44d0824832b364c99774114b6ce7ef3ed`; the generator is built on a
  branch of the `daml` repository, from its most recent upstream `main`.
- **Input.** A cold read of `docs/lf-embedding/` by a fresh session, asked
  where it would get stuck. Main findings: "refines" was nowhere defined; no
  way was named to get the engine's transactions for step 1.3; the typed
  ledger state of phase 1 was to be thrown away in phase 3; several "done
  when" criteria could not be checked; text and links that break once the
  documents are copied.
- **Done.**
  - `SpliceLean/Sidequest/Refinement.lean` (new, a proposal): transition
    systems whose steps carry the acting parties, reachability, and
    `Refines` as a forward simulation through an abstraction function, with
    the supply and ownership models as systems. Two open points are TODOs
    in the file: whether the acting parties are a commit's requesters when
    authority is delegated through a contract, and that the supply model's
    single actor is taken to be any one of them.
  - `plan.md`: where each part lives (new repository, damlc branch, Canton
    pin); `Refinement.lean` and the prelude on the take-along list; a
    section on which reviews block; phase 0 with tool setup, the PoC on the
    new Lean, and two spikes (build damlc from source; obtain the engine's
    transactions); phase 1 with an untyped state from the start, the ledger
    model as a step of its own, and the validity theorem after the first
    proofs with a limit of three sessions; phase 3 only adds versions.
  - `START.md`, `README.md`, `AGENTS.template.md`, `background.md`: the
    same decisions; the goal stated once, in `START.md`; reading list
    extended; references that survive being copied.
- **Not done.** The Daml half of this repository's gate was not run (`dpm`
  is not on the path); the change touches no Daml.
- **Awaiting review:** `Refinement.lean`, and the plan as it now stands.

### 2026-12-13: review of the refinement definition; a phase for other code (REVIEW POINT)

- **Review (maintainer, commit `f8e0bf7`).** (1) On who takes a concrete
  step: prove against the vetting state of the registry alone, and have the
  model track the delegations that are allowed. Missing from the plan: how
  to prove that other Daml code adds no delegations and that a registry's
  refinement stays valid when that code is vetted too; a phase of its own,
  a kind of non-interference, for templates and for interfaces. (2) Should
  the ownership system allow any superset of the parties?
- **Done.**
  - `Refinement.lean`: the review's first point is now the file's stated
    position (requesters only, registry packages only, delegations in the
    model); other code is the remaining TODO. For (2): nothing to add.
    Every premise of a step is of the form "these parties are among those
    acting", so both models already allow any larger group; proved as
    `supply_monotone` and `ownership_monotone` (`System.Monotone` is new).
  - `plan.md`: a new phase 3, "other code on the same ledger"; upgrades,
    scale and Amulet are now phases 4, 5 and 6. Step 2.3 changed.
- **Finding.** "Other code adds no delegations" cannot hold of arbitrary
  code. A choice on a foreign contract runs with its signatories' authority
  and can exercise the registry's choices with it. `SimpleDvP` does this:
  bob's `AcceptAndSettle`, requested by bob alone, transfers alice's asset
  on the strength of her signature on the proposal, and `SimpleAsset` knows
  of no delegation. So with requesters as a step's parties, `SimpleAsset`
  next to `SimpleDvP` does not refine the ownership model. Step 2.3 now
  records this as a Lean example, and step 3.2 compares three ways out:
  restrict the other code; take as a step's parties those who authorize the
  registry's outermost actions; or track foreign delegations in the model.
- **Awaiting review:** the revised `Refinement.lean` and phase 3.

### 2026-12-13: other code: idea agreed, phase moved behind `TestTokenV1`; ownership model agreed

- **Decided (maintainer).** The key proof idea for other code: prove
  against the registry alone, then accept that parties can delegate their
  own authority. Of the three options of the previous entry, the second: a
  step's parties are those who authorize the registry's outermost actions.
  The token standard does not require the admin's signature explicitly but
  was designed with interface non-interference in mind. Other code is
  tackled later, after `TestTokenV1`, with `TradingAppV2` to test the
  formulations. The ownership model is good: no longer a proposal.
- **Done.** `OwnershipModel.lean`: "PROPOSAL, awaiting review" removed from
  its title. `Refinement.lean`: the agreed idea in the TODO on other code.
  `plan.md`: upgrades are phase 3 again; phase 4 is `TestTokenV1` (moved
  out of the scale phase) followed by other code on the trading app, with
  the agreed idea in place of the options; scale is phase 5, Amulet phase
  6; step 2.3 only records the `SimpleDvP` run. `README.md` and
  `background.md` follow.
- **Awaiting review:** phase 4 of the plan.

### 2026-12-13: the work moves onto one branch of `daml`; no new repository

- **Decided (maintainer).** Build the generator and validate the approach
  on a branch of the `daml` repository instead of a new repository: easy to
  share with open-source contributors, easy to change damlc, it is where
  the generator ends up, and the experiments become its unit and
  integration tests. Early phases vendor Daml and change it where required,
  logging the changes with the code; later phases use the DARs of Splice's
  releases. If Lean is tricky to fit into Bazel, it stays to the side and
  the CI scripts call it.
- **Concerns raised, none blocking.** The branch is public, so the copied
  ledger model and everything else on it is; the Canton reference commit is
  in a private repository and `daml` pins a different Canton release for
  its tests; a long-lived branch falls behind upstream; `daml`'s AI policy
  asks that a named person can answer for every line.
- **Done.** `plan.md`: "Where the work lives" rewritten for one branch and
  one self-contained directory (`sdk/daml-lean/` suggested), Lean to the
  side of Bazel, a `SOURCE.md` per vendored example, released DARs from
  phase 4; phase 0 loses the naming step, the wait for a repository and the
  licence; steps 1.1 to 1.6 do not depend on building damlc.
  `AGENTS.template.md`: rules for a public branch, vendored Daml and
  upstream. `START.md`, `README.md`, `background.md` follow.

### 2026-12-13: Canton reference is what `daml` pins; no ceremony for the branch

- **Decided (maintainer).** Use the most recent commit of `daml` and the
  Canton version it pins. Commit in the maintainer's name and optimise for
  the delivery of the proof of concept; no concern about the branch being
  public.
- **Done.** `docs/lf-embedding/`: the Canton reference is the version in
  `sdk/canton/canton_version.bzl` of the branch (currently a snapshot of
  commit `ef9dd45c`, present in `canton-private`), which replaces the
  earlier pin `3965e3f`; the rules for a public branch are replaced by a
  short one on speed.
