# Splice Lean experiment

## Purpose

Gain experience in proving meaningful properties about a realistic code base: the Daml code of
Splice, mirrored in Lean 4, with proofs written by agents. This is an experiment. What we learn
about the process matters as much as the theorems.

## How it works

For each target, the same loop:

1. **Fix the Daml code** that is the target, at a pinned Splice commit.
2. **Mirror** it in Lean: types, templates and choices become Lean definitions, on top of a Lean
   model of the Daml ledger (contracts, transactions, authorization).
3. **Run a transfer in the mirror:** a Lean test that executes the happy path of a transfer, to
   show that the mirror can do what the Daml code does and that the property is not vacuous.
4. **State a property** about all ledger states that any sequence of authorized transactions can
   reach. The maintainer reviews the statement.
5. **Prove it**, adding the code one choice at a time.

The first property is **ownership**: an owner's holdings change only with that owner's consent,
given directly or through a contract they signed.

We start with a very small target and work up to Splice Amulet in three stages.

**What is fixed and what is not.** The fixed rules, the stages and the review points are the
maintainer's. The rest of this document describes the course we expect and the defaults to start
from. Agents are expected to deviate when what they learn says so, and to record why in the
journal.

## Fixed rules

- **Small increments.** Each one builds and lands with no new axioms and no `sorry`, except for a
  property that has been stated and not yet proved.
- **Mirror, don't redesign.** A Lean definition that mirrors Daml code cites its source at the
  pinned Splice commit, and keeps a recognisable name and shape.
- **Show the property is not vacuous.** The Lean mirror is executable, and a Lean test runs the
  happy path of a transfer through to the point where the holding changes owner. A property about
  a mirror in which no transfer can happen proves nothing.
- **Deviations are written down.** Wherever the mirror differs from Daml semantics: what, why, and
  the effect on the properties proved so far.
- **The maintainer owns the property statements.** Agents propose statements and prove them. If a
  statement turns out to be false, show the counterexample and stop; do not weaken it.
- **Keep a journal.** Short dated entries: what was done, what was hard, what was decided and why.

## Review points

The maintainer reviews, and work waits for agreement:

- the repository setup proposed in Stage 0;
- any Daml code written for a stage (the stripped-down modules) and its Daml Script tests;
- every property statement, together with every definition it depends on (what counts as
  reachable, as a transaction step, as a holding, as consent), before the proof effort starts;
- the end of each stage, before the next one starts.

## Stage 0: Set up the repository by learning from the best

Study how successful agent-driven Lean projects are set up, write up which of their practices fit
an experiment of this size (and which do not yet), and propose this repository's setup: agent
instructions, file layout, checks, CI. Prefer the minimum that keeps the fixed rules enforceable.

Starting points:

- [leanprover/con-leche](https://github.com/leanprover/con-leche): a verified Lean checker written
  by agents under close maintainer supervision.
- [kim-em/hex-dev](https://github.com/kim-em/hex-dev): humans write specifications, agents write
  code and proofs.
- [Kiro's harness verification](https://kiro.dev/blog/harness-properties-in-lean/): an agent
  models existing code in Lean, tests each model against the real code, and proves or falsifies
  properties.
- [kim-em/lean-zip](https://github.com/kim-em/lean-zip) and the official Lean agent skills,
  [leanprover/skills](https://github.com/leanprover/skills).
- Leonardo de Moura's talk
  ["Scaling Lean for AI"](https://leodemoura.github.io/static/svil-palo-alto-2026/), for further
  projects and current Lean tooling for agents.

## Stages 1 to 3

Every stage is about **transfers only** (no allocations) and proves **ownership**. The code is in
[hyperledger-labs/splice](https://github.com/hyperledger-labs/splice) under
`token-standard/examples/`.

| Stage | Target | What is new |
|---|---|---|
| 1 | `TestTokenV1`, interfaces inlined | the whole method and its infrastructure, on one small module |
| 2 | `TestTokenV2` through the V1 transfer API, custom authorization removed | a second implementation of the same API: accounts, separate locked holdings, minting by offer |
| 3 | Splice Amulet | a production code base; transfers through the token-standard interfaces |

### Stage 1: `TestTokenV1` with interfaces inlined

`TestTokenV1` is a single module of about 300 lines. It implements transfers through the
token-standard interfaces: a factory choice that creates a transfer offer, and choices on the offer
to accept, reject or withdraw it.

Expected course:

1. Write a **stripped-down Daml version** as a single module: only what transfers need, with the
   interfaces inlined as types and ordinary choices, including the choices that are implemented
   purely in the interfaces. Port the token's existing Daml Script tests for transfers to it, so
   that the trimmed code is tested in Daml. *Review point.*
2. Build the **Lean infrastructure** this module needs: types and pure functions, then templates,
   choices and updates, then the ledger model and reachability.
3. **State ownership** for the test token. *Review point.* Two facts the statement has to deal
   with: a token is signed by both its owner and the instrument admin, and an open transfer offer
   is itself the holding for the offered amount until it is accepted, rejected or withdrawn.
4. **Prove it**, one choice at a time (see "Coverage" below). Once the choices it uses are
   mirrored, write the Lean test that runs the happy path of a transfer, following the ported
   Daml Script test.

Done when: the ported Daml Script tests pass on the stripped-down module, ownership is proved for
all its transfer choices, the Lean test runs through the transfer, and the journal says what to
change before Stage 2.

### Stage 2: `TestTokenV2` through the V1 transfer API

`TestTokenV2` implements the V2 token standard, and the V1 transfer interfaces on top of it
(`transferFactoryV1_transferDefaultImplUsingV2` and the other V1-via-V2 implementations in
`splice-token-standard-utils`). This stage covers **only the V1 transfer path**: the V1 factory
choice, and accepting, rejecting and withdrawing the resulting instruction. The question: how does
the Stage 1 escrow abstraction (`docs/stage1-escrow.md`) fare on a different implementation of the
same API?

Differences already visible in the code:

- **Accounts** (an owner and an optional provider) instead of parties; special accounts without an
  owner for minting and burning.
- **The offer is not the holding.** Instructing a transfer archives the inputs and creates a
  separate `Token` whose lock expires at the transfer's `executeBefore`. Once it has expired, the
  sender can spend that token as an ordinary input (`fetchAndArchiveUnlockedToken` accepts expired
  locks), and settling the offer then fails. What counts as pending depends on time.
- **Minting by offer** (`TokenRules_OfferMint`): the admin offers new tokens from the mint
  account, and the receiver accepts. Minting to others no longer needs a two-party commit.
- **A generic authorization model** (`actionAuthorizers`, `availableActions`, `AccountConfig`,
  some 600 lines), which the token's own documentation says to remove or specialise.

Expected course:

1. **Agree what replaces the custom authorization**: who controls and signs instead. *Review
   point.*
2. Write a **stripped-down Daml version** as in Stage 1: only the V1 transfer path, interfaces
   inlined, the utils' V1-via-V2 implementations included, the authorization replaced as agreed.
   Port the token's V1 transfer tests (`TestTransferInstructionV1`). *Review point.*
3. **State the escrow spec and abstraction for V2**, reusing Stage 1's where it fits, and record
   every difference. Say how each pinned Stage 1 property translates. *Review point*, before the
   proof effort starts.
4. **Mirror and prove**, one choice at a time, on the Stage 1 ledger model. Write the Lean test for
   the V1 happy path, including a mint by offer.

Done when: the ported V1 transfer tests pass on the stripped-down module, the agreed V2 escrow spec
is proved (`refines` and the corollaries agreed for this stage), the Lean test runs through the
transfer, and the journal compares the two abstractions: what carried over, what changed, and
why.

### Stage 3: Splice Amulet

Transfers of Amulet as exercised through the token-standard interfaces, down to
`AmuletRules_Transfer`. Scoped with the maintainer once Stage 2 is done.

## Orientation

Progress within a stage moves along the dimensions below. For each, this section gives the known
problems and a default. The choices are the agents' to make.

### Language features

The Lean model has to grow from types and pure functions, to templates, choices and updates, to a
ledger model with reachability, and later to interfaces and perhaps contract keys. How to cut and
order this is open, within these bounds:

- **Plain Lean definitions, not an interpreter.** Daml types, templates and choices are mirrored
  as Lean structures and functions. Do not build a representation of Daml programs with an
  evaluator for it.
- **An open world.** Reachable states are those produced by any sequence of transactions that
  Daml's authorization and consistency rules allow, submitted by any parties, honest or not. Other
  code on the ledger is not mirrored; it is modelled abstractly, as contracts with arbitrary
  signatories and transactions that may do anything those rules permit. A model in which only the
  target's own choices can happen is too weak.
- **Only what the property needs.** The ledger model covers contracts, transactions,
  authorization and consistency. Privacy, time beyond what the choices check, and anything else
  come in only when a property depends on them.

The known problem is partiality. Daml expressions can fail; Lean's pure fragment cannot. Pure
Daml translates directly to pure, total Lean, since most pure Daml code is written to be total.
For the few functions that really are partial, decide when the first case comes up. The options
are a junk value where Daml would fail, a precondition on the inputs, or a result type that
carries failure (as [Aeneas](https://github.com/AeneasVerif/aeneas) does for Rust). A junk value
lets the mirror reach more states than Daml does, which is sound for a safety property such as
ownership; record it as a deviation.

### Fidelity of built-in types

The known problem is `Decimal`, which has a fixed scale, rounds, and fails on overflow. Default:
model it as a rational number, which is total, exact and executable, record that as a deviation,
and raise fidelity only when a property depends on it.

### Coverage of the code

Which templates and choices to bring in, and in what order, is the dimension to think about most
carefully. Definitions should never pile up ahead of the proofs.

Default: start with the templates and **zero choices**, and state and prove the property there.
Then add **one choice at a time**, going through the proofs again for each new choice.

### Properties

Properties are about contracts on the ledger and the transactions that create and consume them.

The ownership statement must say something about the code. Where the owner signs their holdings,
"a holding is consumed only with the owner's authority" follows from Daml's authorization rule
alone, whatever the choices do. That part is worth proving once, about the ledger model, but it is
not the result. The substance is in what happens on the owner's behalf: once an owner has signed a
contract that others can act on, such as a transfer offer, each choice on that contract does only
what the contract says, to the amount, the receiver and the deadline it names. The statement has
to cover holdings going up as well as down.

Expect the statement to need strengthening across multi-step workflows, such as a transfer that
completes only when the receiver accepts. Finding the right formulation is part of the experiment,
and the statement will differ in detail from stage to stage.

Further properties, such as total supply accounting, come later, when the maintainer says so.

### Revisit regularly

At regular points, and at least at the end of each stage, step back and look over the mirrored
code and the proofs. Ask whether common infrastructure would make the Daml code easier to state in
Lean or the proofs easier to carry out, and build it when it would.
