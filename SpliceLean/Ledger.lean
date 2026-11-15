import SpliceLean.Daml.Prelude

/-!
# The ledger model

A Lean model of the Canton ledger, following the ledger model of cf-docs
(`_refs/cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx`,
cited below as LM) and the Daml-LF spec. It is generic in two parameters:

* `T`, the contracts of the templates. Their signatories, observers and
  `ensure` clause come from a `Template T` instance.
* `Ch`, the choices (other than `Archive`, which every template has). Their
  controllers, consumption and bodies come from a `Choices T Ch` instance. A
  body is a Lean function in the `Update` monad below.

**A closed package set.** `T` and `Ch` are *all* the templates and choices on
the ledger: the model corresponds to a fixed package vetting state in which
only the target packages are vetted (maintainer decision 2026-11-15;
DEVIATIONS.md, D8).

**Single-requester, single-command commits.** Every commit has exactly one
requester and one root command (maintainer decisions 2026-11-15;
DEVIATIONS.md, D9 and D10).

**What is checked, and where.** A commit is one command (`Cmd`). The function
`exec1` runs it against the active contracts, and produces the transaction (a
single root `Action`, LM "Actions") or fails. It checks:

* *consistency* (LM "Consistency"): every used contract is active, and a
  consuming exercise archives its contract before its consequences run (LM
  "Execution order": a node executes before its consequences);
* *conformance* (LM "Conformance"): creates satisfy `ensure`; an exercise has
  the choice's controllers as actors (the command does not name them, as in
  the Ledger API) and, as consequences, exactly what the mirrored body does;
* *authorization* (LM "Well-authorization"): the required authorizers of every
  node are in its authorization context, which is the requester at the root
  and the actors plus the input contract's signatories below an exercise.

The command checks the root action (`exec1`); the bodies check their own
actions through the `Update` primitives (`create`, `fetch`, `archive`). Both
apply the same rule (LM "Required authorizers").
-/

namespace Ledger

open Daml

/-- Contract ids. Fresh ids are allocated from a counter (DEVIATIONS.md, D3).
Spec: canton/community/daml-lf/spec/contract-id.rst -/
abbrev ContractId := Nat

/-- The parties in `xs` are all in `ys`.
Model: list inclusion, used as set inclusion of parties -/
def subset (xs ys : List Party) : Bool := xs.all (· ∈ ys)

/-- The same parties, as sets.
Model: set equality of party lists -/
def sameParties (xs ys : List Party) : Bool := subset xs ys && subset ys xs

/-- A template: the `signatory`, `observer` and `ensure` clauses.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L61-L68 -/
class Template (T : Type) where
  signatories : T → List Party
  observers : T → List Party
  ensure : T → Bool

/-- Signatories and observers.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L65-L66 -/
def stakeholders {T : Type} [Template T] (t : T) : List Party :=
  Template.signatories t ++ Template.observers t

/-- The active contracts, in creation order, and the next fresh contract id.
Archived contracts are removed. This is the UTxO set of LM "Inputs and
outputs", the active contract set (ACS).
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L144-L149 -/
structure State (T : Type) where
  active : List (ContractId × T)
  nextId : ContractId
  deriving Repr

namespace State
variable {T : Type}

/-- The empty ledger.
Model: reachability starts from the empty ledger -/
def empty : State T := ⟨[], 0⟩

/-- The active contract with this id, if any.
Model: lookup in the active contracts -/
def lookup (s : State T) (cid : ContractId) : Option T :=
  s.active.lookup cid

/-- Add a contract under a fresh id.
Model: fresh ids from a counter (DEVIATIONS.md, D3) -/
def add (s : State T) (t : T) : ContractId × State T :=
  (s.nextId, ⟨s.active ++ [(s.nextId, t)], s.nextId + 1⟩)

/-- Archive the contract with this id.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L144-L145 -/
def remove (s : State T) (cid : ContractId) : State T :=
  { s with active := s.active.filter (·.1 != cid) }

end State

/-- The choice of an Exercise node: the `Archive` choice every template has,
or one of the choices `Ch`.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L75-L79 -/
inductive ChoiceRef (Ch : Type) where
  | archive
  | choice (ch : Ch)
  deriving DecidableEq, Repr

/-- An action: a Create, Fetch or Exercise node with its consequences. The
input contract is recorded in Fetch and Exercise nodes, as in LM diagrams;
exercise results are not (DEVIATIONS.md, D4).
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L59-L101 -/
inductive Action (T Ch : Type) where
  | create (cid : ContractId) (c : T)
  | fetch (cid : ContractId) (c : T) (actors : List Party)
  | exercise (cid : ContractId) (c : T) (choice : ChoiceRef Ch)
      (actors : List Party) (consuming : Bool) (consequences : List (Action T Ch))
  deriving Repr

/-- What a Daml `Update` runs in: the authorization context and the ledger
time of the commit.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L745-L752 -/
structure Env where
  authorizers : List Party
  now : Time
  deriving Repr

/-- Daml's `Update`: reads the environment and the active contracts, and
either fails with a message or returns a result, the new active contracts,
and the actions it performed, in execution order.
Model: a state-and-writer monad over the ledger, with failure -/
def Update (T Ch α : Type) : Type :=
  Env → State T → Except Text (α × State T × List (Action T Ch))

namespace Update
variable {T Ch : Type}

/-- `pure`: no effect.
Model: monad structure of `Update` -/
def pure' {α} (a : α) : Update T Ch α := fun _ s => .ok (a, s, [])

/-- `>>=`: run `m`, then `f` on its result; the actions are concatenated.
Model: monad structure of `Update` -/
def bind' {α β} (m : Update T Ch α) (f : α → Update T Ch β) : Update T Ch β :=
  fun e s => match m e s with
    | .error err => .error err
    | .ok (a, s₁, as₁) => match f a e s₁ with
      | .error err => .error err
      | .ok (b, s₂, as₂) => .ok (b, s₂, as₁ ++ as₂)

instance : Monad (Update T Ch) where
  pure := pure'
  bind := bind'

/-- Daml `fail` / `abort`: the transaction fails.
Daml: daml/sdk/compiler/damlc/daml-stdlib-src/DA/Internal/Fail.daml:L29-L30 -/
def fail {α} (msg : Text) : Update T Ch α := fun _ _ => .error msg

/-- `isLedgerTimeGE t`: is the ledger time at or after `t`? The ledger time is
the commit's, chosen by the submitter (DEVIATIONS.md, D2).
Daml: daml/sdk/compiler/damlc/daml-stdlib-src/DA/Time.daml:L115-L116 -/
def isLedgerTimeGE (t : Time) : Update T Ch Bool :=
  fun e s => .ok (decide (t ≤ e.now), s, [])

variable [Template T]

/-- `create`: the template's `ensure` holds, the signatories are non-empty and
all authorize, and the contract gets a fresh id.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L723-L725 -/
def create (t : T) : Update T Ch ContractId := fun e s =>
  let sigs := Template.signatories t
  if !Template.ensure t then .error "template precondition violated"
  else if sigs.isEmpty then .error "no signatories"
  else if !subset sigs e.authorizers then .error "missing authorization (create)"
  else
    let (cid, s') := s.add t
    .ok (cid, s', [.create cid t])

/-- `fetch`: the contract is active; its actors are the authorizers that are
stakeholders, and there must be at least one. The template check is the
caller's (a `match` on `T`).
Spec: canton/community/daml-lf/spec/daml-lf-2.rst:L851-L853 -/
def fetch (cid : ContractId) : Update T Ch T := fun e s =>
  match s.lookup cid with
  | some t =>
    let actors := e.authorizers.filter (· ∈ stakeholders t)
    if actors.isEmpty then .error "missing authorization (fetch)"
    else .ok (t, s, [.fetch cid t actors])
  | none => .error "contract not active"

/-- `archive`: exercise the `Archive` choice, whose controllers are the
signatories, consuming and without consequences.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L723-L725 -/
def archive (cid : ContractId) : Update T Ch Unit := fun e s =>
  match s.lookup cid with
  | some t =>
    let sigs := Template.signatories t
    if !subset sigs e.authorizers then .error "missing authorization (archive)"
    else .ok ((), s.remove cid, [.exercise cid t .archive sigs true []])
  | none => .error "contract not active"

end Update

/-- The choices: controllers, whether consuming, and the mirrored body. The
body runs with the actors and the input contract's signatories as
authorizers, after the input contract is archived if the choice is consuming.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L603-L612 -/
class Choices (T Ch : Type) where
  controllers : T → Ch → List Party
  consuming : Ch → Bool
  body : ContractId → T → Ch → Update T Ch Unit

/-- The command of a commit: the root action to perform, as in the Ledger
API's `Command`. An exercise names the contract and the choice (with its
argument) and nothing else: its actors are not part of the command, but are
computed as the choice's controllers (for `Archive`, the signatories). Its
consequences are computed by the mirrored code. The Ledger API has no fetch
command.
Spec: canton/community/ledger-api-proto/src/main/protobuf/com/daml/ledger/api/v2/commands.proto:L18-L63 -/
inductive Cmd (T Ch : Type) where
  | create (c : T)
  | archive (cid : ContractId)
  | exercise (cid : ContractId) (ch : Ch)
  deriving Repr

section Exec
variable {T Ch : Type} [Template T] [Choices T Ch]

/-- Required authorizers in the context, and non-empty.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L723-L725 -/
def authorized (required authorizers : List Party) : Bool :=
  !required.isEmpty && subset required authorizers

/-- Execute one command in an environment: check it and produce its action.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L853-L866 -/
def exec1 (e : Env) (s : State T) : Cmd T Ch → Except Text (State T × Action T Ch)
  | .create c =>
    if !authorized (Template.signatories c) e.authorizers then .error "missing authorization (create)"
    else if !Template.ensure c then .error "template precondition violated"
    else let (cid, s') := s.add c; .ok (s', .create cid c)
  | .archive cid =>
    match s.lookup cid with
    | none => .error "contract not active"
    | some c =>
      let actors := Template.signatories c
      if !authorized actors e.authorizers then .error "missing authorization (archive)"
      else .ok (s.remove cid, .exercise cid c .archive actors true [])
  | .exercise cid ch =>
    match s.lookup cid with
    | none => .error "contract not active"
    | some c =>
      let actors := Choices.controllers c ch
      if actors.isEmpty then .error "no controllers"
      else if !subset actors e.authorizers then .error "missing authorization (exercise)"
      else
        let s₁ := if Choices.consuming (T := T) ch then s.remove cid else s
        match Choices.body cid c ch ⟨actors ++ Template.signatories c, e.now⟩ s₁ with
        | .error err => .error err
        | .ok ((), s₂, as) =>
          .ok (s₂, .exercise cid c (.choice ch) actors (Choices.consuming (T := T) ch) as)

end Exec

/-- A commit: its single requester (the `actAs` party; DEVIATIONS.md, D9), the
ledger time it runs at, and its single command (D10).
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L162 -/
structure Commit (T Ch : Type) where
  requester : Party
  now : Time
  cmd : Cmd T Ch
  deriving Repr

/-- Apply a commit: the requester authorizes the root action. The result is
the new ledger state and the transaction, a single root action.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L749-L751 -/
def applyCommit {T Ch : Type} [Template T] [Choices T Ch] (s : State T) (c : Commit T Ch) :
    Except Text (State T × Action T Ch) :=
  exec1 ⟨[c.requester], c.now⟩ s c.cmd

/-- The ledger states that any sequence of valid commits, by any requesters,
can reach from the empty ledger.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L853-L866 -/
inductive Reachable (T Ch : Type) [Template T] [Choices T Ch] : State T → Prop where
  | empty : Reachable T Ch State.empty
  | step {s s' : State T} {tx : Action T Ch} (c : Commit T Ch) :
      Reachable T Ch s → applyCommit s c = .ok (s', tx) → Reachable T Ch s'

/-- `s'` is reached from `s` by zero or more valid commits, by any
requesters.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L853-L866 -/
inductive Follows (T Ch : Type) [Template T] [Choices T Ch] : State T → State T → Prop where
  | refl (s : State T) : Follows T Ch s s
  | step {s s' s'' : State T} {tx : Action T Ch} (c : Commit T Ch) :
      applyCommit s c = .ok (s', tx) → Follows T Ch s' s'' → Follows T Ch s s''

/-- A run: the commits applied so far from the empty ledger, each with the
transaction it produced, oldest first, and the state they reach. Reachability
with its history.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L166-L170 -/
inductive Run (T Ch : Type) [Template T] [Choices T Ch] :
    List (Commit T Ch × Action T Ch) → State T → Prop where
  | empty : Run T Ch [] State.empty
  | step {hist : List (Commit T Ch × Action T Ch)} {s s' : State T} {tx : Action T Ch}
      (c : Commit T Ch) :
      Run T Ch hist s → applyCommit s c = .ok (s', tx) → Run T Ch (hist ++ [(c, tx)]) s'

/-- Every node of an action, in execution order (pre-order).
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L417-L418 -/
def Action.nodes {T Ch : Type} : Action T Ch → List (Action T Ch)
  | a@(.exercise _ _ _ _ _ cs) => a :: nodesOf cs
  | a => [a]
where
  /-- The nodes of a list of actions. -/
  nodesOf : List (Action T Ch) → List (Action T Ch)
    | [] => []
    | a :: as => Action.nodes a ++ nodesOf as

end Ledger
