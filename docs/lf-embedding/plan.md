# Embedding Daml-LF in Lean: the steps

The steps towards the goal stated in [START.md](START.md), following the
[recommendation](README.md). Like the recommendation, this is an initial
foray (2026-12-13) and will profit from review and refinement; expect the later phases to change
with what the earlier ones teach.

## How the plan is built

- **Small code first.** Every part of the pipeline (generator, builtin library, ledger model,
  specs, proofs, CI) first meets 25 lines of Daml. Problems of design show up there in
  hours. Problems of scale come later, one at a time.
- **One new difficulty per phase.** Phase 0 is the repository. Phase 1 is the pipeline. Phase 2 is more of the language.
  Phase 3 is upgrades. Phase 4 is scale. Do not start a phase early: upgrades in particular
  change the ledger model, and are much easier to fit in while the model is small.
- **Know the output before you automate it.** In each phase, first write by hand the Lean you
  want, prove something with it, and only then make the generator produce it.
- **The generator covers what the current example needs, and nothing else.** When it meets an LF
  construct it does not know, it stops with a clear error. Do not translate ahead.
- **The engine is the reference for semantics.** What a Daml program does is what Canton's
  Daml-LF engine does with it (`community/daml-lf` in the Canton repository, at the version
  Splice deploys). Read its source when in doubt, cite file and line, and settle disagreements
  by running it. The Daml-LF specification has not kept up with LF 2.x; use it, and the
  ledger-model documentation, as inspiration and for vocabulary.
- **Two independent checks on the Lean ledger model.** Against the engine, by running the same
  scripts through both (step 1.3). Against the declarative ledger model, by proving that every
  ledger the Lean model can reach is valid in its sense (step 1.4).
- **Every step ends with something that runs** and a short journal entry: what was done, what
  was learned, what should change in the recommendation.

## Where to do the work, and what to take along

This repository holds the first forays into the topic: a hand-written Lean mirror of two test
tokens, with proofs, and two abstract models. They taught what this recommendation says, and the
recommendation departs from most of what they did. An engineer or an agent who starts inside this
repository will imitate what is there. So:

**Do the work in a fresh repository.** The agent proposes its name, chosen for the long-term goal
in [START.md](START.md) and not for the first phases or for this plan; the maintainer creates it
and shares it into the workspace, where it sits next to the other repositories under `repos/`.
Take along only what the table marks.

| In this repository | Status | Use it |
|---|---|---|
| `docs/lf-embedding/` (recommendation, background, this plan, `poc/`) | initial foray, under review | **Take along.** It is the brief. |
| `SpliceLean/Sidequest/SupplyModel.lean` | proposed; revised over several reviews; five registries refine it by *informal* proof (`docs/supply-refinement/`); nothing is proved against code | **Take along**, as a given statement (below). |
| `SpliceLean/Sidequest/OwnershipModel.lean`, the high-level ownership model | proposed on 2026-12-13 and revised that day; its last revision awaits review; no refinement, formal or informal, has been attempted | **Take along**, as a given statement that is likely to change. |
| `SpliceLean/Sidequest/DetailedOwnershipModel.lean`, the detailed ownership model | a draft, not agreed, not aligned with the high-level model | Leave it. |
| `LedgerModel/Basis` and `LedgerModel/Validation` in the repository `dar-distribution-design`, directory `lean/` | a Lean formalisation of the detailed ledger model of the Canton documentation: values, nodes, actions, commits, ledgers; consistency, conformance, authorization and validity; and a second, inductive definition of validity proved equivalent. About 1,400 lines, Lean 4.36, no `sorry`. Private repository, no licence yet | **Take along** (the maintainer owns it). Use its types for transactions, and its validity as a check (step 1.4). Leave `PartyVetting/` and `AppInstances/` there; read `PartyVetting/` in phase 3. |
| `docs/supply-refinement/` | informal proofs, some chapters awaiting review | Read for phase 5: it shows what the abstraction functions of real registries look like. Not needed before. |
| `DEVIATIONS.md` | complete for the hand-written mirror | Use as a **checklist**: the new ledger model has to take a position on each entry (amounts, time, contract ids, privacy, vetting, requesters). Do not copy the positions. |
| `SpliceLean/Ledger*.lean` | works; hand-written `Update` type, typed state, one requester, one command, closed package set | Read once for the authorization rules and for the idea of an effect (`Effect`, `Lawful`). **Do not port it**: the recommendation changes its foundations. |
| `SpliceLean/Stage1`, `Stage2`, `daml/stage*` | hand-written mirrors of *stripped-down* Daml; Stage 1 proved, Stage 2 not | Do not imitate. Stage 1's proofs serve once, as a size comparison in step 4.1. |
| The properties `ownership`, `total_supply` and the escrow specs of Stage 1 and 2 | agreed for Stage 1, proposed for Stage 2 | Superseded as property statements by the two models. |
| `docs/EXPERIMENT.md`, the root `AGENTS.md`, `scripts/lint.py`, `tests/…/Pins.lean` | the rules and gates of the mirror experiment | The working rules below carry over. "Mirror, don't redesign", source citations on every definition and the stages do not: they are about code written by hand. |
| `JOURNAL.md`, `docs/stage*.md` | history | Not needed. |

**The two models are given, and may be wrong.** They are the property statements, and the
maintainer owns them. Their role in phases 1 to 3 is to be tried on small code: if a model
cannot express what `SimpleAsset` or `SimpleDvP` does, or allows what should be forbidden, that
is a finding to report with the example, not something to adjust on the way. They use `Rat` for
amounts and `String` for parties; an abstraction function maps the generated types to these.

**Working rules.** The ones that carry over from the experiment are in
[AGENTS.template.md](AGENTS.template.md), which phase 0 installs in the new repository.

## The example code

| Code | Source | Size | Brings |
|---|---|---|---|
| `SimpleAsset` | [`daml`, `sdk/docs/source/overview/explanations/ledger-model/daml/SimpleAsset.daml`](https://github.com/digital-asset/daml/blob/main/sdk/docs/source/overview/explanations/ledger-model/daml/SimpleAsset.daml) | 1 template, 2 choices, 25 lines | `create`, a consuming and a non-consuming choice, `assert`, party equality |
| `SimpleDvP` | `SimpleDvP.daml`, same directory | 3 templates, 4 choices, 90 lines | nested `exercise`, `fetch`, contract ids in payloads, tuples, record equality through `Eq`, a second module |
| `SimpleAsset` v2 | made in phase 3, following ["Writing your first upgrade"](https://github.com/canton-network/cf-docs/blob/main/docs-main/appdev/modules/m6-writing-first-upgrade.mdx) | one new `Optional` field, one new choice | upgrades |
| `TestTokenV1` | Splice, `token-standard/examples/splice-test-token-v1`, as released | small | amounts, lists, interfaces, the token standard |
| Amulet | Splice | large | the real target |

The first two are the examples of the ledger-model documentation, which also explains their
transactions step by step. Their files contain Daml Script tests (a double spend, a theft, an
authorization error). Move the templates into a package of their own, with the scripts in a test
package, so that the DAR to translate depends only on the standard library.

## Phase 0: the repository

Goal: a place to work in which the rules are clear and the gate runs, before there is anything
to prove. Keep it minimal; every later phase adds to the gate what it needs.

| Step | Do | Done when |
|---|---|---|
| 0.1 Name | Propose a name and a one-line description for the repository, from the long-term goal. Ask the maintainer to create it and share it into the workspace. | The repository is under `repos/`. |
| 0.2 Contents | Copy in: `docs/lf-embedding/`; the two model files with the small prelude they import; `LedgerModel/Basis` and `LedgerModel/Validation`. One Lake package, one Lean toolchain (4.36 or later, as the ledger model needs; `poc/` was written for 4.35 and may need small changes). Record where each file came from (repository and commit). Pin the Canton version that Splice deploys and note where its engine source is checked out for reading. | `lake build` builds the models and the ledger model. |
| 0.3 Rules | Install [AGENTS.template.md](AGENTS.template.md) as `AGENTS.md`, adapted to the host setup. Start `JOURNAL.md`, `ASSUMPTIONS.md` (empty) and the proof-debt file (empty). | A new session that reads only `AGENTS.md` and `START.md` knows what to do next. |
| 0.4 Tools | Check that Lean, `dpm` and the Daml SDK work: build the `poc/`, and build and test an empty Daml package. | Both run; missing tools are reported, not worked around. |
| 0.5 Gate | Write `scripts/check.sh` with what exists so far: the Lean build without warnings, a check that `sorry` occurs only where the proof-debt file lists it, the Daml build and tests. Run it in CI if the host offers one. | The gate passes on the repository as it is, and fails when a `sorry` is added to a definition. |

Review point: the adapted `AGENTS.md` and the layout of the repository.

## Phase 1: the whole pipeline, on `SimpleAsset`

Goal: one template goes through every stage, from DAR to a proved property checked in CI.

| Step | Do | Done when | Teaches |
|---|---|---|---|
| 1.1 Look at the LF | Build the DAR. Read its LF (`damlc inspect`) next to the Daml until every line is understood. | You can explain each LF definition, including the ones the compiler added. | What the generator's input really looks like. |
| 1.2 Write the target by hand | Write the Lean the generator should produce for `SimpleAsset`: the types, the two choices, in the failure monad and the `Update` stack. Write the few builtins it needs and a new, executable ledger model with a *typed* state. A run produces a `LedgerModel.Ledger`: use that library's nodes, actions, commits and values, so `encode` to `Value` is needed from the start. Follow the engine for behaviour; go through `DEVIATIONS.md` as a checklist and record each position taken. | It builds, and a Lean test runs a transfer. | The shape of generated code; whether the monad and the stack are pleasant to use. |
| 1.3 Compare with the engine | Run the Daml Script scenarios in the Lean model too. Compare the transactions, node by node, and the failures, by hand. | The same scenarios succeed and fail in both, with the same transactions. | Whether the Lean ledger model does what the engine does; what a differential test needs. |
| 1.4 Valid ledgers | Prove, once and for any contract code: every ledger the Lean ledger model can reach is valid in the sense of `LedgerModel` (consistent, well-authorized, well-formed, and conformant to the contract model that the code induces). The inductive definition of validity is the convenient target. | The theorem is proved without `sorry`, or the mismatch is reported with the run that shows it. | Whether the operational model and the declarative ledger model agree; which side is wrong where they do not. |
| 1.5 First proofs | State and prove the effect summaries of `Transfer` and `Present` with `vcgen`. Then prove that `SimpleAsset` refines the supply model and the ownership model, with every asset counting 1 and the issuer as admin. Propose the abstraction functions first and wait for review. | Both refinements are proved without `sorry`, or a mismatch with a model is reported with its example. | Whether effect summaries and `vcgen` work as recommended; the first test of the two models against code. |
| 1.6 Generator, first version | Make the generator produce the file of step 1.2 from the DAR. | Its output equals the hand-written file up to formatting, and the proofs of 1.5 pass on it unchanged. | How to read LF; what has to be recovered (names, classes, locations). |
| 1.7 The loop | Add to CI: regenerate and compare, the lock file, the list of open proofs, the pinned statements. Then change the Daml (add a choice), regenerate, and repair. | A Daml change shows up as a small Lean diff, and CI names the proofs to repair. | What a change costs; whether the generated Lean is stable. |

Review points: the positions taken on the ledger model's assumptions (after 1.2); the abstraction
functions (in 1.5, before proving); at the end, the generated Lean and what phase 1 taught,
including any finding about the two models or the ledger model.

## Phase 2: more of the language, on `SimpleDvP`

Goal: the generator and the specs handle code that calls other code. Same order as phase 1:
hand-written target, engine comparison, proofs, generator, CI.

| Step | Do | Teaches |
|---|---|---|
| 2.1 Translate | Extend target and generator to `SimpleDvP`. | Nested exercises and recursion through the choice table; type classes and generic equality, through `fetchedAsset == expected`; references between modules; the first standard-library functions. |
| 2.2 Compose specs | Prove the summary of `Settle` from the summary of `Transfer`, and of `AcceptAndSettle` from `Accept` and `Settle`. Do it in the competing formulations (direct, effect summary, and separation logic if the first two are painful; background, section 6). | Which formulation composes; this decides the spec shape for everything later. |
| 2.3 Properties | Both refinements still hold with the DvP package present. A DvP is the ownership model's delegation: an owner puts an asset under the control of the parties who may settle. | Properties across packages; whether the ownership model's `delegate` and `spend` fit authority that is delegated through a contract. |
| 2.4 Standard library | For each standard-library function the model uses: translate it, and prove the lemma that links it to Lean's function. | The cost per library function; whether dictionaries can be turned back into classes. |

Review point: the chosen spec formulation, and the list of LF features met so far with how each
was translated.

## Phase 3: upgrades, on `SimpleAsset` v2

Goal: fit in upgrading while everything is small. Until here the ledger state is typed and there
is one version of each package.

| Step | Do | Done when |
|---|---|---|
| 3.1 Make the upgrade | Release `SimpleAsset` as v1. Make v2: a new `Optional` field and a new choice that sets it. Check it with the upgrade checker; run a script in which v1 and v2 code use each other's contracts. | You have seen an upgrade, a downgrade, and a downgrade that fails. |
| 3.2 Freeze | Write the `freeze` script and freeze v1 (background, section 3, "File layout"). | v1 and the working copy build side by side. |
| 3.3 Untyped state | Change the ledger model: contracts are stored as untyped values, and `Reachable` takes the set of vetted versions (`LedgerModel/PartyVetting` shows one way to model vetting). Generate `decode`. Re-prove step 1.4: `LedgerModel`'s well-formedness asks nodes on a contract to agree on its template id and argument, which upgrades break as stated; propose the adjusted definition to the maintainer. | The proofs of phases 1 and 2 pass again, through the lifting theorem, and reachable ledgers are valid under the adjusted definition. |
| 3.4 The typed view | Generate `upcast` and its lemmas. Prove that every reachable contract decodes at v2. | The theorem is proved for the two versions. |
| 3.5 Properties across versions | Prove the two compatibility obligations, and from them the refinements of phase 1 for a ledger on which v1 and v2 are both vetted. | The same refinement statements as in phase 1 hold, now over v2's templates. |

Review point: the ledger model with untyped state, and the cost of the new version in proof
lines, split into generated and hand-written.

## Phase 4: scale

Goal: find out what breaks when the code gets large. The architecture is fixed by now; each step
measures one thing.

| Step | Do | Measures |
|---|---|---|
| 4.1 `TestTokenV1` | Generate it from Splice's DAR, not from this repository's stripped-down copy, and prove the two refinements. | Amounts, lists, `Numeric` and interfaces; proof size, with Stage 1 of this repository as a rough comparison. |
| 4.2 Coverage | Run the generator, without proofs, on the Amulet DAR and everything it depends on. | The share of definitions Lean accepts, and why the rest fail (positivity, universes, generic builtins). Decides whether LF remains the level to generate from (background, section 2). |
| 4.3 Build | Build all generated Lean of 4.2. | Build time and memory. |
| 4.4 History | Replay a series of real Splice commits to one package, and one SDK bump. | The size of the generated diff and of the repair per commit. |
| 4.5 Differential tests | Automate the comparison of step 1.3 for whole test suites. | How much of the translation the existing tests cover. |
| 4.6 A real upgrade | Take two released versions of a Splice package from `daml/dars/` and run phase 3 on them, without the properties. | Whether the generated upgrade lemmas go through for real type changes. |

Before 4.1, replay MainNet history through the supply model's abstraction function, to test the
model before proving against it (background, section 6).

## Phase 5: Amulet

The supply and ownership refinements for Amulet, then for a second registry that imports the
models. Plan it after phase 4; its shape depends on what was measured there, and on where the
two models stand by then.

## Kicking off

Point a new session at [START.md](START.md); it is written to be the only thing a session needs
to be told. For example:

```
Read docs/lf-embedding/START.md and take up the work where it stands.
```

The first session proposes the repository's name and stops for it to be created; later sessions
find their place from its journal.

One session per step, or per phase for the short ones. Each phase has an explicit scope; what is
out of scope in phase 1 is `SimpleDvP`, upgrades, an untyped ledger state, standard-library
functions that `SimpleAsset` does not use, and any generality in the generator beyond
`SimpleAsset`.

## What each phase decides

| After phase | Decided |
|---|---|
| 0 | The rules of engagement and the layout of the repository. |
| 1 | Is the pipeline workable at all; the shape of generated code; whether the Lean ledger model agrees with the engine and with the declarative ledger model. |
| 2 | The spec formulation; how type classes are translated. |
| 3 | The ledger model; the layout of versions. |
| 4 | Whether to generate from LF or from GHC Core; whether the approach scales to Amulet. |
