import SpliceLean.Daml.Prelude

/-!
# The ledger model

A Lean model of the Canton ledger, following the ledger model of cf-docs
(`_refs/cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx`,
cited below as LM) and the Daml-LF spec. It is generic in two parameters:

* `T`, the contracts of the *target templates*, those whose code is
  mirrored. Their signatories, observers and `ensure` clause come from a
  `Template T` instance.
* `Ch`, the target choices (other than `Archive`, which every template has).
  Their controllers, consumption and bodies come from a `Choices T Ch`
  instance. A body is a Lean function in the `Update` monad below.

**The open world.** Contracts of all other templates are `OtherContract`s,
with arbitrary signatories, observers and payload. Their choices are not
mirrored: an exercise on an other contract has whatever consequences the
submitter writes down (`Cmd.exerciseOther`), subject only to the ledger's
rules. So the transactions are those of any code on the ledger, honest or
not, that Daml's authorization and consistency rules allow.

**What is checked, and where.** A commit is a list of commands (`Cmd`). The
function `exec` walks them in execution order (LM "Execution order", the
pre-order of the tree) against the active contracts, and produces the
transaction (`Action`s, LM "Actions") or fails. It checks:

* *consistency* (LM "Consistency"): every used contract is active, and a
  consuming exercise archives its contract before its consequences run;
* *conformance* (LM "Conformance"): target creates satisfy `ensure`; a target
  exercise has the choice's controllers as actors and, as consequences,
  exactly what the mirrored body does;
* *authorization* (LM "Well-authorization"): the required authorizers of every
  node are in its authorization context, which is the requesters at the root
  and the actors plus the input contract's signatories below an exercise.

Target code checks the same rules through the `Update` primitives (`create`,
`fetch`, `archive`), so both halves of the model enforce one definition.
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

/-- The static part of a target template: the `signatory`, `observer` and
`ensure` clauses.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L61-L68 -/
class Template (T : Type) where
  signatories : T → List Party
  observers : T → List Party
  ensure : T → Bool

/-- A contract of a template that is not mirrored. Anything may be on the
ledger: any signatories (non-empty, checked at creation), any observers, any
payload.
Model: the open world (docs/EXPERIMENT.md, "An open world") -/
structure OtherContract where
  signatories : List Party
  observers : List Party
  payload : Nat
  deriving DecidableEq, Repr

/-- A contract instance: of a target template, or of any other template.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L61-L68 -/
inductive Contract (T : Type) where
  | target (t : T)
  | other (o : OtherContract)
  deriving DecidableEq, Repr

namespace Contract
variable {T : Type} [Template T]

/-- The `signatory` clause; in LM, the signatories of a Create node.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L65 -/
def signatories : Contract T → List Party
  | .target t => Template.signatories t
  | .other o => o.signatories

/-- Signatories and observers.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L65-L66 -/
def stakeholders : Contract T → List Party
  | .target t => Template.signatories t ++ Template.observers t
  | .other o => o.signatories ++ o.observers

end Contract

/-- The active contracts, in creation order, and the next fresh contract id.
Archived contracts are removed. This is the UTxO set of LM "Inputs and
outputs".
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L144-L149 -/
structure State (T : Type) where
  active : List (ContractId × Contract T)
  nextId : ContractId
  deriving Repr

namespace State
variable {T : Type}

/-- The empty ledger.
Model: reachability starts from the empty ledger -/
def empty : State T := ⟨[], 0⟩

/-- The active contract with this id, if any.
Model: lookup in the active contracts -/
def lookup (s : State T) (cid : ContractId) : Option (Contract T) :=
  s.active.lookup cid

/-- Add a contract under a fresh id.
Model: fresh ids from a counter (DEVIATIONS.md, D3) -/
def add (s : State T) (c : Contract T) : ContractId × State T :=
  (s.nextId, ⟨s.active ++ [(s.nextId, c)], s.nextId + 1⟩)

/-- Archive the contract with this id.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L144-L145 -/
def remove (s : State T) (cid : ContractId) : State T :=
  { s with active := s.active.filter (·.1 != cid) }

end State

/-- The choice of an Exercise node: the `Archive` choice every template has, a
target choice, or a choice of another template (named by a number).
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L75-L79 -/
inductive ChoiceRef (Ch : Type) where
  | archive
  | target (ch : Ch)
  | other (name : Nat)
  deriving DecidableEq, Repr

/-- An action: a Create, Fetch or Exercise node with its consequences. The
input contract is recorded in Fetch and Exercise nodes, as in LM diagrams. The
exercise result and choice arguments are not recorded: target choice
arguments are in `Ch`; other choices' arguments and every result are
irrelevant to the ledger (DEVIATIONS.md, D4).
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L59-L101 -/
inductive Action (T Ch : Type) where
  | create (cid : ContractId) (c : Contract T)
  | fetch (cid : ContractId) (c : Contract T) (actors : List Party)
  | exercise (cid : ContractId) (c : Contract T) (choice : ChoiceRef Ch)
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
    let (cid, s') := s.add (.target t)
    .ok (cid, s', [.create cid (.target t)])

/-- `fetch`: the contract is active and of a target template; its actors are
the authorizers that are stakeholders, and there must be at least one.
Spec: canton/community/daml-lf/spec/daml-lf-2.rst:L851-L853 -/
def fetch (cid : ContractId) : Update T Ch T := fun e s =>
  match s.lookup cid with
  | some (.target t) =>
    let actors := e.authorizers.filter (· ∈ Contract.stakeholders (.target t))
    if actors.isEmpty then .error "missing authorization (fetch)"
    else .ok (t, s, [.fetch cid (.target t) actors])
  | some (.other _) => .error "wrongly typed contract"
  | none => .error "contract not active"

/-- `archive`: exercise the `Archive` choice, whose controllers are the
signatories, consuming and without consequences.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L723-L725 -/
def archive (cid : ContractId) : Update T Ch Unit := fun e s =>
  match s.lookup cid with
  | some (.target t) =>
    let sigs := Template.signatories t
    if !subset sigs e.authorizers then .error "missing authorization (archive)"
    else .ok ((), s.remove cid, [.exercise cid (.target t) .archive sigs true []])
  | some (.other _) => .error "wrongly typed contract"
  | none => .error "contract not active"

end Update

/-- The target choices: controllers, whether consuming, and the mirrored body.
The body runs with the actors and the input contract's signatories as
authorizers, after the input contract is archived if the choice is consuming.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L603-L612 -/
class Choices (T Ch : Type) where
  controllers : T → Ch → List Party
  consuming : Ch → Bool
  body : ContractId → T → Ch → Update T Ch Unit

/-- A command: what a submitter, or the code of an other contract, asks for.
Target exercises name only the choice; their consequences are computed by the
mirrored code. Exercises on other contracts list their consequences, which
may be anything.
Model: the open world (docs/EXPERIMENT.md, "An open world") -/
inductive Cmd (T Ch : Type) where
  | create (c : Contract T)
  | fetch (cid : ContractId) (actors : List Party)
  | archive (cid : ContractId) (actors : List Party)
  | exercise (cid : ContractId) (ch : Ch) (actors : List Party)
  | exerciseOther (cid : ContractId) (name : Nat) (actors : List Party)
      (consuming : Bool) (body : List (Cmd T Ch))
  deriving Repr

section Exec
variable {T Ch : Type} [Template T] [Choices T Ch]

/-- Required authorizers in the context, and non-empty.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L723-L725 -/
def authorized (required authorizers : List Party) : Bool :=
  !required.isEmpty && subset required authorizers

mutual
/-- Execute one command in an environment: check it and produce its action.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L853-L866 -/
def exec1 (e : Env) (s : State T) : Cmd T Ch → Except Text (State T × Action T Ch)
  | .create c =>
    if !authorized c.signatories e.authorizers then .error "missing authorization (create)"
    else match c with
      | .target t =>
        if !Template.ensure t then .error "template precondition violated"
        else let (cid, s') := s.add c; .ok (s', .create cid c)
      | .other _ => let (cid, s') := s.add c; .ok (s', .create cid c)
  | .fetch cid actors =>
    match s.lookup cid with
    | none => .error "contract not active"
    | some c =>
      if !authorized actors e.authorizers then .error "missing authorization (fetch)"
      else if !subset actors c.stakeholders then .error "fetch by non-stakeholder"
      else .ok (s, .fetch cid c actors)
  | .archive cid actors =>
    match s.lookup cid with
    | none => .error "contract not active"
    | some c =>
      if !sameParties actors c.signatories then .error "actors are not the controllers"
      else if !authorized actors e.authorizers then .error "missing authorization (archive)"
      else .ok (s.remove cid, .exercise cid c .archive actors true [])
  | .exercise cid ch actors =>
    match s.lookup cid with
    | some (.target t) =>
      if !sameParties actors (Choices.controllers t ch) then .error "actors are not the controllers"
      else if !authorized actors e.authorizers then .error "missing authorization (exercise)"
      else
        let s₁ := if Choices.consuming (T := T) ch then s.remove cid else s
        match Choices.body cid t ch ⟨actors ++ Template.signatories t, e.now⟩ s₁ with
        | .error err => .error err
        | .ok ((), s₂, as) =>
          .ok (s₂, .exercise cid (.target t) (.target ch) actors (Choices.consuming (T := T) ch) as)
    | some (.other _) => .error "wrongly typed contract"
    | none => .error "contract not active"
  | .exerciseOther cid name actors consuming body =>
    match s.lookup cid with
    | some (.other o) =>
      if !authorized actors e.authorizers then .error "missing authorization (exercise)"
      else
        let s₁ := if consuming then s.remove cid else s
        match exec ⟨actors ++ o.signatories, e.now⟩ s₁ body with
        | .error err => .error err
        | .ok (s₂, as) => .ok (s₂, .exercise cid (.other o) (.other name) actors consuming as)
    | some (.target _) => .error "wrongly typed contract"
    | none => .error "contract not active"

/-- Execute a list of commands in order: a transaction, or the consequences
of an exercise.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L124-L126 -/
def exec (e : Env) (s : State T) : List (Cmd T Ch) → Except Text (State T × List (Action T Ch))
  | [] => .ok (s, [])
  | c :: cs =>
    match exec1 e s c with
    | .error err => .error err
    | .ok (s₁, a) => match exec e s₁ cs with
      | .error err => .error err
      | .ok (s₂, as) => .ok (s₂, a :: as)
end

end Exec

/-- A commit: its requesters (the `actAs` parties), the ledger time it runs at,
and its commands.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L162 -/
structure Commit (T Ch : Type) where
  requesters : List Party
  now : Time
  cmds : List (Cmd T Ch)
  deriving Repr

/-- Apply a commit: the requesters are non-empty and authorize the root
actions. The result is the new ledger state and the transaction.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L749-L751 -/
def applyCommit {T Ch : Type} [Template T] [Choices T Ch] (s : State T) (c : Commit T Ch) :
    Except Text (State T × List (Action T Ch)) :=
  if c.requesters.isEmpty then .error "no requesters"
  else exec ⟨c.requesters, c.now⟩ s c.cmds

/-- The ledger states that any sequence of valid commits, by any requesters,
can reach from the empty ledger.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L853-L866 -/
inductive Reachable (T Ch : Type) [Template T] [Choices T Ch] : State T → Prop where
  | empty : Reachable T Ch State.empty
  | step {s s' : State T} {tx : List (Action T Ch)} (c : Commit T Ch) :
      Reachable T Ch s → applyCommit s c = .ok (s', tx) → Reachable T Ch s'

end Ledger
