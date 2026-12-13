# Embedding Daml-LF in Lean: the steps

How to start on the [recommendation](README.md). Like the recommendation, this is an initial
foray (2026-12-13) and will profit from review and refinement; expect the later phases to change
with what the earlier ones teach.

## How the plan is built

- **Small model first.** Every part of the pipeline (generator, builtin library, ledger model,
  specs, proofs, CI) first meets a model of 25 lines of Daml. Problems of design show up there in
  hours. Problems of scale come later, one at a time.
- **One new difficulty per phase.** Phase 1 is the pipeline. Phase 2 is more of the language.
  Phase 3 is upgrades. Phase 4 is scale. Do not start a phase early: upgrades in particular
  change the ledger model, and are much easier to fit in while the model is small.
- **Know the output before you automate it.** In each phase, first write by hand the Lean you
  want, prove something with it, and only then make the generator produce it.
- **The generator covers what the current model needs, and nothing else.** When it meets an LF
  construct it does not know, it stops with a clear error. Do not translate ahead.
- **Every step ends with something that runs** and a short journal entry: what was done, what
  was learned, what should change in the recommendation.

Before starting, read [README.md](README.md), sections 1 and 2 of
[background.md](background.md), and this repository's [EXPERIMENT.md](../EXPERIMENT.md), whose
rules apply here too (small increments, no `sorry` in definitions, the maintainer owns the
property statements).

## The models

| Model | Source | Size | Brings |
|---|---|---|---|
| `SimpleAsset` | [`daml`, `sdk/docs/source/overview/explanations/ledger-model/daml/SimpleAsset.daml`](https://github.com/digital-asset/daml/blob/main/sdk/docs/source/overview/explanations/ledger-model/daml/SimpleAsset.daml) | 1 template, 2 choices, 25 lines | `create`, a consuming and a non-consuming choice, `assert`, party equality |
| `SimpleDvP` | `SimpleDvP.daml`, same directory | 3 templates, 4 choices, 90 lines | nested `exercise`, `fetch`, contract ids in payloads, tuples, record equality through `Eq`, a second module |
| `SimpleAsset` v2 | made in phase 3, following ["Writing your first upgrade"](https://github.com/canton-network/cf-docs/blob/main/docs-main/appdev/modules/m6-writing-first-upgrade.mdx) | one new `Optional` field, one new choice | upgrades |
| `TestTokenV1` | this repository, `daml/stage1/` | 3 templates | amounts, lists, the token standard; proofs exist to compare with |
| Amulet | Splice | large | the real target |

The first two are the examples of the ledger-model documentation, which also explains their
transactions step by step. Their files contain Daml Script tests (a double spend, a theft, an
authorization error). Move the templates into a package of their own, with the scripts in a test
package, so that the DAR to translate depends only on the standard library.

## Phase 1: the whole pipeline, on `SimpleAsset`

Goal: one template goes through every stage, from DAR to a proved property checked in CI.

| Step | Do | Done when | Teaches |
|---|---|---|---|
| 1.1 Look at the LF | Build the DAR. Read its LF (`damlc inspect`) next to the Daml until every line is understood. | You can explain each LF definition, including the ones the compiler added. | What the generator's input really looks like. |
| 1.2 Write the target by hand | Write the Lean the generator should produce for `SimpleAsset`: the types, the two choices, in the failure monad and the `Update` stack. Write the few builtins it needs and a ledger model with a *typed* state, taking this repository's `Ledger.lean` as the starting point. | It builds, and a Lean test runs a transfer. | The shape of generated code; whether the monad and the stack are pleasant to use. |
| 1.3 Compare with the engine | Run the Daml Script scenarios in the Lean model too. Compare the transactions and the failures by hand. | The same scenarios succeed and fail in both. | Whether the ledger model is right; what a differential test needs. |
| 1.4 First proofs | State and prove the effect summaries of `Transfer` and `Present` with `vcgen`. From them prove two properties: an asset's owner changes only with the owner's authority; and the assets of an issuer refine the supply model with every asset counting 1. | Both properties are proved without `sorry` and reviewed. | Whether effect summaries and `vcgen` work as recommended. |
| 1.5 Generator, first version | Make the generator produce the file of step 1.2 from the DAR. | Its output equals the hand-written file up to formatting, and the proofs of 1.4 pass on it unchanged. | How to read LF; what has to be recovered (names, classes, locations). |
| 1.6 The loop | Add to CI: regenerate and compare, the lock file, the list of open proofs, the pinned statements. Then change the Daml (add a choice), regenerate, and repair. | A Daml change shows up as a small Lean diff, and CI names the proofs to repair. | What a change costs; whether the generated Lean is stable. |

Review point: the generated Lean, the two property statements, and what phase 1 taught.

## Phase 2: more of the language, on `SimpleDvP`

Goal: the generator and the specs handle code that calls other code. Same order as phase 1:
hand-written target, engine comparison, proofs, generator, CI.

| Step | Do | Teaches |
|---|---|---|
| 2.1 Translate | Extend target and generator to `SimpleDvP`. | Nested exercises and recursion through the choice table; type classes and generic equality, through `fetchedAsset == expected`; references between modules; the first standard-library functions. |
| 2.2 Compose specs | Prove the summary of `Settle` from the summary of `Transfer`, and of `AcceptAndSettle` from `Accept` and `Settle`. Do it in the competing formulations (direct, effect summary, and separation logic if the first two are painful; background, section 6). | Which formulation composes; this decides the spec shape for everything later. |
| 2.3 Properties | Ownership still holds with the DvP package present; `Settle` swaps the two owners or fails. | Properties across packages; authority that is delegated through a contract. |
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
| 3.3 Untyped state | Change the ledger model: contracts are stored as untyped values, and `Reachable` takes the set of vetted versions. Generate `encode` and `decode`. | The proofs of phases 1 and 2 pass again, through the lifting theorem. |
| 3.4 The typed view | Generate `upcast` and its lemmas. Prove that every reachable contract decodes at v2. | The theorem is proved for the two versions. |
| 3.5 Properties across versions | Prove the two compatibility obligations, and from them the properties of phase 1 for a ledger on which v1 and v2 are both vetted. | The same property statements as in phase 1 hold, now over v2's templates. |

Review point: the ledger model with untyped state, and the cost of the new version in proof
lines, split into generated and hand-written.

## Phase 4: scale

Goal: find out what breaks when the code gets large. The architecture is fixed by now; each step
measures one thing.

| Step | Do | Measures |
|---|---|---|
| 4.1 `TestTokenV1` | Generate it and re-prove this repository's Stage 1 properties on the generated code. | Proof size against the hand-written mirror; amounts, lists and `Numeric`. |
| 4.2 Coverage | Run the generator, without proofs, on the Amulet DAR and everything it depends on. | The share of definitions Lean accepts, and why the rest fail (positivity, universes, generic builtins). Decides whether LF remains the level to generate from (background, section 2). |
| 4.3 Build | Build all generated Lean of 4.2. | Build time and memory. |
| 4.4 History | Replay a series of real Splice commits to one package, and one SDK bump. | The size of the generated diff and of the repair per commit. |
| 4.5 Differential tests | Automate the comparison of step 1.3 for whole test suites. | How much of the translation the existing tests cover. |
| 4.6 A real upgrade | Take two released versions of a Splice package from `daml/dars/` and run phase 3 on them, without the properties. | Whether the generated upgrade lemmas go through for real type changes. |

Before 4.1, replay MainNet history through the supply model's abstraction function, to test the
model before proving against it (background, section 6).

## Phase 5: Amulet

The supply and ownership properties for Amulet, then for a second registry that imports the
property definitions. Plan it after phase 4; its shape depends on what was measured there.

## What each phase decides

| After phase | Decided |
|---|---|
| 1 | Is the pipeline workable at all; the shape of generated code. |
| 2 | The spec formulation; how type classes are translated. |
| 3 | The ledger model; the layout of versions. |
| 4 | Whether to generate from LF or from GHC Core; whether the approach scales to Amulet. |
