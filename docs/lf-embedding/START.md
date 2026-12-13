# Start here

The entry point for a session that takes up this work. Read this file first; it says what the
work is for, what to read next, and where to begin.

Status: an initial foray (2026-12-13). The goal is settled; the recommendation, the plan and the
two models are proposals that will profit from review and refinement. Part of the job is to find
out where they are wrong.

## The long-term goal

**Lean proofs of a Daml package's key correctness properties are maintained side by side with
its Daml code, as a normal part of developing it.**

What that means when it is reached:

- *Side by side.* The proofs live in the repository of the Daml code. A change to the Daml and
  the repair of its proofs go through the same review and CI, and a release requires the proofs
  to be complete.
- *Shared properties.* What it means for a token-standard registry to be correct is defined
  once, in Splice, as small abstract models. Splice proves that Amulet and its test tokens
  refine them. Other registries (the DA registry, Circle's stablecoin) import the same models,
  prove the same refinements, and add properties of their own.
- *About what ships.* The theorems are about the Daml-LF in the released DAR, and they hold on
  a ledger where several versions of a package are in use at once.
- *Affordable.* Agents do most of the proving and repairing; people review property statements
  and decide when a proof cannot be repaired.

Nobody expects the first phases to get near this. They exist to find a way of working that can
get there. So judge every decision by two questions: does it still make sense for Amulet, with
upgrades, kept up over years of changes? And is it the smallest thing that teaches something
now? When the two pull apart, take the small step and write down what it leaves open.

## What exists

| File | What it is |
|---|---|
| [README.md](README.md) | The recommendation, in brief: how to get Daml-LF into Lean and how to organise specs and proofs. |
| [plan.md](plan.md) | The phases and steps, from one template to Amulet; and which parts of the earlier experiment to take along. |
| [background.md](background.md) | The options behind each recommendation. Read a section when the plan sends you there or when you doubt a recommendation. |
| [AGENTS.template.md](AGENTS.template.md) | The rules of engagement for the new repository, to be installed in phase 0. |
| [poc/VcgenPoc.lean](poc/VcgenPoc.lean) | A toy that shows the failure monad and `vcgen` working. |
| `SpliceLean/Sidequest/SupplyModel.lean`, `OwnershipModel.lean` | The two abstract models, the property statements to prove refinements of. Proposals; the ownership model is days old. |

The rest of the repository this file sits in is an earlier experiment with a different approach
(a mirror of the Daml written by hand). It will mislead you if you browse it. `plan.md` has a
table of the few parts worth a look, and why.

## What to do

1. Read [README.md](README.md), then [plan.md](plan.md) as far as the end of phase 1, then
   sections 1, 2 and 4 of [background.md](background.md), then the two model files.
2. Find out where you are in the plan: the journal of the new repository says which step was
   done last. If there is no new repository yet, you are at phase 0.
3. Do the next step. One step at a time, in the plan's order, under the rules of
   [AGENTS.template.md](AGENTS.template.md) (in the new repository: its `AGENTS.md`).
4. Stop at every review point, and whenever a step's "done when" cannot be met. Say what you
   found; do not work around it.

For phase 0 you need a place for the new repository. If you were not given one, ask for it;
that is the only thing to ask before starting.

## How to report

At the end of a session, and at each review point:

- what was done, with the commit;
- what was learned, especially anything that contradicts the recommendation, the plan or a
  model, with the example that shows it;
- what should change in these documents, as a proposal;
- the next step.

Disagreement with these documents is wanted. They were written before any of this was tried.
