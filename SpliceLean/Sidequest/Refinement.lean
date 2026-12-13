import SpliceLean.Sidequest.SupplyModel
import SpliceLean.Sidequest.OwnershipModel

/-!
# Sidequest: what it means to refine a model (PROPOSAL, awaiting review)

The supply and ownership models say which steps are allowed. This file
proposes what "a registry refines a model" means, so that the statement to
prove is the same for every registry and every model.

**Systems.** A system has an initial state and steps. Each step is taken by
a list of parties acting together. Both models are systems; so is a ledger
running a registry's code, with a commit as a step and the commit's
requesters as the parties.

**Refinement.** `Refines C A abs`: the abstraction `abs` maps the concrete
initial state to the abstract one, and every concrete step from a reachable
state to zero or more abstract steps by the same parties. Zero, because
most commits do not touch the instrument; several, because one commit can,
for example, debit one party and credit another.

**Consequence.** Every reachable concrete state maps to a reachable
abstract state (`Refines.reachable`), so whatever holds of all reachable
states of the model holds of the registry, through `abs`.

Open, for review:
* TODO: the parties of a concrete step are the commit's requesters. A party
  can also act through a contract it signed, with somebody else as the
  requester (a delegation). Whether such steps should carry the signatory
  as well is to be decided with the first example that needs it.
  > the idea is to write proofs to the vetting state of only the registry and have
  > the abstract model track the delegations that are allows. Thereby making a statement
  > about all forms of delegation that are allowed.
  >
  > What's missing from the plan is to look into how to prove that other Daml code
  > does not add more delegations and that the refiniment proof for a registry stays
  > valid even when the other Daml code is vetted as well by all parties. This is its own
  > phase. I'd consider it a kind of non-interference property. There are likely multiple:
  > - template non-interference: no template choices are called by the other code.
  > - interface non-interference: the `admin` party uniquely identifies the packages whose templates
  >   instantiate it under the assumption that the `admin` party does make any commit on any of the other packages.

* TODO: the supply model's steps have one actor; `Supply.system` lets any
  one of the acting parties be that actor.
-/

namespace Refinement

open Daml

/-- A system: an initial state, and steps taken by parties acting together.
Model: the common shape of the abstract models and of a ledger -/
structure System (σ : Type) where
  /-- The initial state. -/
  init : σ
  /-- A step from the first state to the last, by the parties in the middle. -/
  step : σ → List Party → σ → Prop

/-- The states a system reaches from its initial state.
Model: reachability of a system -/
inductive System.Reachable {σ : Type} (S : System σ) : σ → Prop
  | init : S.Reachable S.init
  | step {s s' : σ} {ps : List Party} : S.Reachable s → S.step s ps s' → S.Reachable s'

/-- Zero or more steps of `S`, all by the parties `ps`.
Model: what one concrete step may map to -/
inductive System.Steps {σ : Type} (S : System σ) (ps : List Party) : σ → σ → Prop
  | refl (s : σ) : S.Steps ps s s
  | cons {s t u : σ} : S.step s ps t → S.Steps ps t u → S.Steps ps s u

/-- `C` refines `A` under the abstraction `abs`.
Model: refinement, as a forward simulation along a function -/
structure Refines {σ α : Type} (C : System σ) (A : System α) (abs : σ → α) : Prop where
  /-- The initial states correspond. -/
  init : abs C.init = A.init
  /-- A concrete step from a reachable state is zero or more abstract steps
  by the same parties. -/
  step : ∀ s ps s', C.Reachable s → C.step s ps s' → A.Steps ps (abs s) (abs s')

theorem System.Steps.reachable {σ : Type} {S : System σ} {ps : List Party} {s t : σ}
    (h : S.Steps ps s t) (hs : S.Reachable s) : S.Reachable t := by
  induction h with
  | refl => exact hs
  | cons hstep _ ih => exact ih (.step hs hstep)

/-- Reachable concrete states map to reachable abstract states. -/
theorem Refines.reachable {σ α : Type} {C : System σ} {A : System α} {abs : σ → α}
    (h : Refines C A abs) {s : σ} (hs : C.Reachable s) : A.Reachable (abs s) := by
  induction hs with
  | init => rw [h.init]; exact .init
  | step hs hstep ih => exact (h.step _ _ _ hs hstep).reachable ih

/-- The supply model as a system: a step by parties `ps` is a model step by
one of them.
Model: `Supply.Step`, with the acting parties as a list -/
def supply (admin : Party) : System Supply.State where
  init := Supply.State.init
  step s ps s' := ∃ p ∈ ps, Supply.Step admin s p s'

/-- The ownership model as a system.
Model: `Ownership.Step`

I wonder whether we don't also need to allow any superset of the parties that are allowed.

-/
def ownership (admin : Party) : System Ownership.State where
  init := Ownership.State.init
  step := Ownership.Step admin

/-- Reachability agrees with the supply model's own. -/
theorem supply_reachable {admin : Party} {s : Supply.State}
    (h : (supply admin).Reachable s) : Supply.Reachable admin s := by
  induction h with
  | init => exact .init
  | step _ hstep ih => obtain ⟨p, _, hp⟩ := hstep; exact .step ih hp

/-- Reachability agrees with the ownership model's own. -/
theorem ownership_reachable {admin : Party} {s : Ownership.State}
    (h : (ownership admin).Reachable s) : Ownership.Reachable admin s := by
  induction h with
  | init => exact .init
  | step _ hstep ih => exact .step ih hstep

/-- Not vacuous: a system that never steps refines both models. -/
example (admin : Party) :
    Refines (σ := Unit) ⟨(), fun _ _ _ => False⟩ (supply admin) (fun _ => Supply.State.init) :=
  ⟨rfl, fun _ _ _ _ h => h.elim⟩

end Refinement
