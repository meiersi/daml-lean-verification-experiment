import SpliceLean.LedgerLemmas

/-!
# The effect of a run on the active contracts

Generic groundwork (agreed 2026-11-15): what a successful run does to the
ACS, read off its actions, independently of the templates and choices.

* `created as`, `consumed as`: the contracts the Create nodes create, and the
  ones the consuming Exercise nodes consume, over all nodes of `as`.
* `Effect s C X s'`: the ACS of `s'` is that of `s`, plus `C`, minus the ids
  in `X`; `C` has fresh ids; `X` consumes each contract once, and only
  contracts that were active or created.
* `Update.Lawful u`: every successful run of `u` from a well-formed state
  has the effect of its actions. Proved for the primitives and closed under
  `bind` and `if`, so a body built from them is lawful by construction.
* `LawfulChoices`: every choice body is lawful. Then every commit has the
  effect of its transaction (`applyCommit_effect`), and the consequences
  (unique ids, sums, lookups, `ensure`) hold on every reachable state.

A stage then only needs, per choice, what its transaction creates and
consumes.
-/

namespace Ledger

open Daml

variable {T Ch : Type}

/-- The contract a node creates: a Create node's.
Model: reading the effect of a transaction off its nodes -/
def Action.createdBy : Action T Ch → Option (ContractId × T)
  | .create cid t => some (cid, t)
  | _ => none

/-- The contract a node consumes: a consuming Exercise node's input.
Model: reading the effect of a transaction off its nodes -/
def Action.consumedBy : Action T Ch → Option (ContractId × T)
  | .exercise cid t _ _ true _ => some (cid, t)
  | _ => none

/-- The contracts created by the nodes of `as`, in execution order.
Model: reading the effect of a transaction off its nodes -/
def created (as : List (Action T Ch)) : List (ContractId × T) :=
  (Action.nodes.nodesOf as).filterMap Action.createdBy

/-- The contracts consumed by the nodes of `as`, in execution order.
Model: reading the effect of a transaction off its nodes -/
def consumed (as : List (Action T Ch)) : List (ContractId × T) :=
  (Action.nodes.nodesOf as).filterMap Action.consumedBy

/-- The ids of a list of entries.
Model: notation for the ids of created or consumed contracts -/
def ids (l : List (ContractId × T)) : List ContractId := l.map (·.1)

/-- The ACS of `s'` is that of `s`, plus the entries `C`, minus the entries
with ids in `X`. `C` has fresh, distinct ids that satisfy `ensure`; `X`
consumes distinct contracts, each active in `s` or created in `C`.
Model: the effect of a run on the ACS -/
structure Effect [Template T] (s : State T) (C X : List (ContractId × T)) (s' : State T) : Prop where
  active : s'.active = (s.active ++ C).filter (fun e => !(ids X).contains e.1)
  nextId_le : s.nextId ≤ s'.nextId
  fresh : ∀ e ∈ C, s.nextId ≤ e.1 ∧ e.1 < s'.nextId
  created_nodup : (ids C).Nodup
  consumed_mem : ∀ e ∈ X, e ∈ s.active ∨ e ∈ C
  consumed_nodup : (ids X).Nodup
  ensure : ∀ e ∈ C, Template.ensure e.2 = true

/-! ### Reading `created` and `consumed` -/

theorem created_nil : created ([] : List (Action T Ch)) = [] := rfl
theorem consumed_nil : consumed ([] : List (Action T Ch)) = [] := rfl

theorem created_append (as₁ as₂ : List (Action T Ch)) :
    created (as₁ ++ as₂) = created as₁ ++ created as₂ := by
  simp [created, nodesOf_append, List.filterMap_append]

theorem consumed_append (as₁ as₂ : List (Action T Ch)) :
    consumed (as₁ ++ as₂) = consumed as₁ ++ consumed as₂ := by
  simp [consumed, nodesOf_append, List.filterMap_append]

theorem created_create (cid : ContractId) (t : T) :
    created [(.create cid t : Action T Ch)] = [(cid, t)] := by
  simp [created, Action.nodes, Action.nodes.nodesOf, Action.createdBy]

theorem consumed_create (cid : ContractId) (t : T) :
    consumed [(.create cid t : Action T Ch)] = [] := by
  simp [consumed, Action.nodes, Action.nodes.nodesOf, Action.consumedBy]

theorem created_fetch (cid : ContractId) (t : T) (actors : List Party) :
    created [(.fetch cid t actors : Action T Ch)] = [] := by
  simp [created, Action.nodes, Action.nodes.nodesOf, Action.createdBy]

theorem consumed_fetch (cid : ContractId) (t : T) (actors : List Party) :
    consumed [(.fetch cid t actors : Action T Ch)] = [] := by
  simp [consumed, Action.nodes, Action.nodes.nodesOf, Action.consumedBy]

theorem created_exercise (cid : ContractId) (t : T) (ch : ChoiceRef Ch) (actors : List Party)
    (b : Bool) (as : List (Action T Ch)) :
    created [Action.exercise cid t ch actors b as] = created as := by
  simp [created, Action.nodes, Action.nodes.nodesOf, List.filterMap_cons, Action.createdBy]

theorem consumed_exercise (cid : ContractId) (t : T) (ch : ChoiceRef Ch) (actors : List Party)
    (b : Bool) (as : List (Action T Ch)) :
    consumed [Action.exercise cid t ch actors b as] =
      (if b then [(cid, t)] else []) ++ consumed as := by
  cases b <;> simp [consumed, Action.nodes, Action.nodes.nodesOf, List.filterMap_cons, Action.consumedBy]

/-! ### List facts -/

theorem filter_true' (l : List (ContractId × T)) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.mpr (fun _ _ => rfl)

theorem lookup_filter_key (p : ContractId → Bool) (cid : ContractId) :
    ∀ l : List (ContractId × T),
      (l.filter (fun e => p e.1)).lookup cid = if p cid then l.lookup cid else none
  | [] => by simp [List.lookup]
  | (k, v) :: l => by
    have ih := lookup_filter_key p cid l
    by_cases hk : cid = k
    · subst hk
      by_cases hp : p cid <;> simp [hp, List.lookup, ih]
    · have hb : (cid == k) = false := by simpa using hk
      by_cases hp : p k <;> simp [hp, List.lookup, hb, ih]

theorem lookup_append (cid : ContractId) :
    ∀ l m : List (ContractId × T), (l ++ m).lookup cid = (l.lookup cid).or (m.lookup cid)
  | [], m => by simp [List.lookup]
  | (k, v) :: l, m => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_append cid l m

/-- Removing the entries with the ids of `X` from a list with unique ids
that contains `X` subtracts the sum over `X`. -/
theorem sum_filter_ids (f : T → Rat) :
    ∀ (X L : List (ContractId × T)), (ids L).Nodup → (ids X).Nodup → (∀ e ∈ X, e ∈ L) →
      ((L.filter (fun e => !(ids X).contains e.1)).map fun e => f e.2).sum =
        (L.map fun e => f e.2).sum - (X.map fun e => f e.2).sum
  | [], L, _, _, _ => by simp [ids, filter_true']; grind
  | x :: X, L, hL, hX, hmem => by
    simp only [ids, List.map_cons, List.nodup_cons] at hX
    have hx : x ∈ L := hmem x (List.mem_cons_self ..)
    let L' := L.filter (·.1 != x.1)
    have hL' : (ids L').Nodup := hL.sublist ((List.filter_sublist).map _)
    have hmem' : ∀ e ∈ X, e ∈ L' := by
      intro e he
      refine List.mem_filter.mpr ⟨hmem e (List.mem_cons_of_mem _ he), ?_⟩
      have : e.1 ≠ x.1 := fun h => hX.1 (h ▸ List.mem_map_of_mem he)
      simpa using this
    have ih := sum_filter_ids f X L' hL' hX.2 hmem'
    have hfilt : L.filter (fun e => !(ids (x :: X)).contains e.1) =
        L'.filter (fun e => !(ids X).contains e.1) := by
      simp only [L', List.filter_filter]
      congr 1; funext e
      simp only [ids, List.map_cons, List.contains_cons]
      cases h1 : (e.1 == x.1) <;> cases h2 : (ids X).contains e.1 <;>
        simp_all [ids, bne, Bool.and_comm]
    have hsub := State.sum_filter_ne f x.1 x.2 L hL (State.lookup_of_mem_nodup hL hx)
    rw [hfilt, ih]
    simp only [L'] at hsub ⊢
    rw [hsub]
    simp only [List.map_cons, List.sum_cons]
    grind

/-! ### Consequences of an effect -/

section Consequences
variable [Template T] {s s' : State T} {C X : List (ContractId × T)}

theorem Effect.ids_nodup (hwf : s.WF) (h : Effect s C X s') : (ids (s.active ++ C)).Nodup := by
  simp only [ids, List.map_append]
  rw [List.nodup_append]
  refine ⟨hwf.1, h.created_nodup, ?_⟩
  intro a ha b hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
  have h1 := hwf.2 e he
  have h2 := (h.fresh e' he').1
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 h2)

/-- An effect keeps the ACS well formed. -/
theorem Effect.wf (hwf : s.WF) (h : Effect s C X s') : s'.WF := by
  refine ⟨?_, ?_⟩
  · rw [h.active]
    exact (h.ids_nodup hwf).sublist ((List.filter_sublist).map _)
  · intro e he
    rw [h.active] at he
    rcases List.mem_append.mp (List.mem_filter.mp he).1 with he' | he'
    · exact Nat.lt_of_lt_of_le (hwf.2 e he') h.nextId_le
    · exact (h.fresh e he').2

/-- **Sums.** Any sum over the ACS changes by the created minus the consumed. -/
theorem Effect.sumBy (hwf : s.WF) (h : Effect s C X s') (f : T → Rat) :
    s'.sumBy f = s.sumBy f + (C.map fun e => f e.2).sum - (X.map fun e => f e.2).sum := by
  simp only [State.sumBy]
  rw [h.active, sum_filter_ids f X _ (h.ids_nodup hwf) h.consumed_nodup
    (fun e he => List.mem_append.mpr (h.consumed_mem e he))]
  simp only [List.map_append, List.sum_append]

/-- **Lookups.** A contract is active afterwards iff it was active before or
created, and not consumed. -/
theorem Effect.lookup (h : Effect s C X s') (cid : ContractId) :
    s'.lookup cid = if (ids X).contains cid then none else (s.lookup cid).or (C.lookup cid) := by
  simp only [State.lookup, h.active]
  rw [lookup_filter_key (fun k => !(ids X).contains k), lookup_append]
  cases (ids X).contains cid <;> rfl

/-- Every contract active afterwards was active before or satisfies `ensure`. -/
theorem Effect.ensure_of_lookup (h : Effect s C X s') {cid : ContractId} {t : T}
    (hl : s'.lookup cid = some t) : s.lookup cid = some t ∨ Template.ensure t = true := by
  rw [h.lookup] at hl
  split at hl
  · cases hl
  · cases h1 : s.lookup cid with
    | some t' => rw [h1] at hl; exact Or.inl (by simpa using hl)
    | none =>
      rw [h1] at hl
      simp only [Option.none_or] at hl
      exact Or.inr (h.ensure _ (State.mem_of_lookup hl))

end Consequences

/-! ### Composing effects -/

section Compose
variable [Template T]

theorem Effect.refl (s : State T) : Effect s [] [] s := by
  refine ⟨?_, Nat.le_refl _, by simp, by simp [ids], by simp, by simp [ids], by simp⟩
  simp [ids, filter_true']

theorem Effect.add (s : State T) (t : T) (hens : Template.ensure t = true) :
    Effect s [(s.nextId, t)] [] (s.add t).2 := by
  refine ⟨?_, Nat.le_succ _, ?_, by simp [ids], by simp, by simp [ids], by simpa using hens⟩
  · simp [State.add, ids, filter_true']
  · simp [State.add]

theorem Effect.remove {s : State T} {cid : ContractId} {t : T} (hl : s.lookup cid = some t) :
    Effect s [] [(cid, t)] (s.remove cid) := by
  refine ⟨?_, Nat.le_refl _, by simp, by simp [ids], ?_, by simp [ids], by simp⟩
  · simp only [State.remove, List.append_nil, ids, List.map_cons, List.map_nil]
    congr 1; funext e
    cases h : e.1 == cid <;> simp_all [bne]
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inl (State.mem_of_lookup hl)

/-- **Sequencing.** Two effects in a row are one effect. -/
theorem Effect.trans {s₁ s₂ s₃ : State T} {C₁ X₁ C₂ X₂ : List (ContractId × T)} (hwf : s₁.WF)
    (h₁ : Effect s₁ C₁ X₁ s₂) (h₂ : Effect s₂ C₂ X₂ s₃) :
    Effect s₁ (C₁ ++ C₂) (X₁ ++ X₂) s₃ := by
  -- every id consumed by the first effect is below the counter after it
  have hX₁ : ∀ e ∈ X₁, e.1 < s₂.nextId := by
    intro e he
    rcases h₁.consumed_mem e he with h | h
    · exact Nat.lt_of_lt_of_le (hwf.2 e h) h₁.nextId_le
    · exact (h₁.fresh e h).2
  have hC₂ : ∀ e ∈ C₂, (ids X₁).contains e.1 = false := by
    intro e he
    have hge := (h₂.fresh e he).1
    have hn : e.1 ∉ ids X₁ := by
      intro hm
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      have := hX₁ x hx
      rw [hxe] at this
      exact absurd this (Nat.not_lt_of_le hge)
    simp [hn]
  refine ⟨?_, Nat.le_trans h₁.nextId_le h₂.nextId_le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₂.active, h₁.active]
    have hC₂f : C₂.filter (fun e => !(ids X₁).contains e.1) = C₂ :=
      List.filter_eq_self.mpr (fun e he => by have := hC₂ e he; simpa using this)
    have hsplit : (s₁.active ++ C₁).filter (fun e => !(ids X₁).contains e.1) ++ C₂ =
        (s₁.active ++ C₁ ++ C₂).filter (fun e => !(ids X₁).contains e.1) := by
      rw [List.filter_append (l₁ := s₁.active ++ C₁), hC₂f]
    rw [hsplit, List.filter_filter, List.append_assoc]
    congr 1; funext e
    simp only [ids, List.map_append, List.contains_append, Bool.not_or, Bool.and_comm]
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact ⟨(h₁.fresh e h).1, Nat.lt_of_lt_of_le (h₁.fresh e h).2 h₂.nextId_le⟩
    · exact ⟨Nat.le_trans h₁.nextId_le (h₂.fresh e h).1, (h₂.fresh e h).2⟩
  · simp only [ids, List.map_append]
    rw [List.nodup_append]
    refine ⟨h₁.created_nodup, h₂.created_nodup, ?_⟩
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (h₁.fresh e he).2 (h₂.fresh e' he').1)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · rcases h₁.consumed_mem e h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append_left _ h')
    · rcases h₂.consumed_mem e h with h' | h'
      · rw [h₁.active] at h'
        rcases List.mem_append.mp (List.mem_filter.mp h').1 with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (List.mem_append_left _ h'')
      · exact Or.inr (List.mem_append_right _ h')
  · simp only [ids, List.map_append]
    rw [List.nodup_append]
    refine ⟨h₁.consumed_nodup, h₂.consumed_nodup, ?_⟩
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
    intro heq
    rcases h₂.consumed_mem e' he' with h' | h'
    · rw [h₁.active] at h'
      have hnot := (List.mem_filter.mp h').2
      have : (ids X₁).contains e'.1 = true := by
        rw [← heq]; simp only [ids, List.contains_eq_any_beq, List.any_eq_true, List.mem_map]
        exact ⟨e.1, ⟨e, he, rfl⟩, by simp⟩
      simp at this hnot; exact hnot this
    · have := hC₂ e' h'
      rw [← heq] at this
      simp only [ids, List.contains_eq_any_beq, List.any_eq_false, List.mem_map] at this
      exact this e.1 ⟨e, he, rfl⟩ (by simp)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact h₁.ensure e h
    · exact h₂.ensure e h

end Compose


/-! ### Lawful updates -/

namespace Update

variable [Template T]

/-- Every successful run of `u` from a well-formed ACS has the effect of the
actions it performs.
Model: the obligation on mirrored code, discharged by construction -/
def Lawful {α : Type} (u : Update T Ch α) : Prop :=
  ∀ e s r s' as, State.WF s → u e s = .ok (r, s', as) → Effect s (created as) (consumed as) s'

theorem lawful_pure {α : Type} (a : α) : Lawful (pure a : Update T Ch α) := by
  intro e s r s' as _ h
  obtain ⟨-, rfl, rfl⟩ := pure_ok h
  exact Effect.refl _

theorem lawful_fail {α : Type} (msg : Text) : Lawful (fail msg : Update T Ch α) := by
  intro e s r s' as _ h; simp at h

theorem lawful_isLedgerTimeGE (t : Time) : Lawful (isLedgerTimeGE t : Update T Ch Bool) := by
  intro e s r s' as _ h
  simp only [isLedgerTimeGE, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  exact Effect.refl _

theorem lawful_create (t : T) : Lawful (create t : Update T Ch ContractId) := by
  intro e s r s' as _ h
  obtain ⟨rfl, -, rfl, hens, -⟩ := create_ok h
  rw [created_create, consumed_create]
  exact Effect.add s t hens

theorem lawful_fetch (cid : ContractId) : Lawful (fetch cid : Update T Ch T) := by
  intro e s r s' as _ h
  simp only [fetch] at h
  split at h
  · split at h
    · cases h
    · cases h
      rw [created_fetch, consumed_fetch]
      exact Effect.refl _
  · cases h

theorem lawful_archive (cid : ContractId) : Lawful (archive cid : Update T Ch Unit) := by
  intro e s r s' as _ h
  simp only [archive] at h
  split at h
  · rename_i t hl
    split at h
    · cases h
    · cases h
      rw [created_exercise, consumed_exercise, created_nil, consumed_nil]
      simpa using Effect.remove hl
  · cases h

theorem lawful_bind {α β : Type} {m : Update T Ch α} {f : α → Update T Ch β}
    (hm : Lawful m) (hf : ∀ a, Lawful (f a)) : Lawful (m >>= f) := by
  intro e s r s' as hwf h
  obtain ⟨a, s₁, as₁, as₂, h1, h2, rfl⟩ := bind_ok h
  have e1 := hm e s a s₁ as₁ hwf h1
  have e2 := hf a e s₁ r s' as₂ (e1.wf hwf) h2
  rw [created_append, consumed_append]
  exact Effect.trans hwf e1 e2

theorem lawful_ite {α : Type} (c : Prop) [Decidable c] {u v : Update T Ch α}
    (hu : Lawful u) (hv : Lawful v) : Lawful (if c then u else v) := by
  split
  · exact hu
  · exact hv

end Update

/-- One step of proving an `Update` lawful: a primitive, a `bind`, an `if`,
a `match`, a `let`, or a binder. `lawful` repeats it. -/
macro "lawful_step" : tactic => `(tactic| first
  | with_reducible exact Ledger.Update.lawful_pure _
  | with_reducible exact Ledger.Update.lawful_fail _
  | with_reducible exact Ledger.Update.lawful_create _
  | with_reducible exact Ledger.Update.lawful_fetch _
  | with_reducible exact Ledger.Update.lawful_archive _
  | with_reducible exact Ledger.Update.lawful_isLedgerTimeGE _
  | with_reducible apply Ledger.Update.lawful_bind
  | with_reducible apply Ledger.Update.lawful_ite
  | split
  | with_reducible intro _)

/-- Prove an `Update` built from the primitives lawful. -/
macro "lawful" : tactic => `(tactic| repeat lawful_step)

/-- Every choice body is lawful: an obligation on the mirrored code of each
stage, discharged by building the bodies from the primitives.
Model: the obligation that lets commit-level facts be proved once -/
class LawfulChoices (T Ch : Type) [Template T] [Choices T Ch] : Prop where
  body_lawful : ∀ (cid : ContractId) (t : T) (ch : Ch),
    (Choices.body cid t ch : Update T Ch Unit).Lawful

section Commits
variable [Template T] [Choices T Ch] [LawfulChoices T Ch]

/-- **Every commit has the effect of its transaction.** -/
theorem applyCommit_effect {s s' : State T} {c : Commit T Ch} {tx : Action T Ch} (hwf : s.WF)
    (hc : applyCommit s c = .ok (s', tx)) : Effect s (created [tx]) (consumed [tx]) s' := by
  obtain ⟨r, now, cmd⟩ := c
  simp only [applyCommit] at hc
  cases cmd with
  | create t =>
    have hens := exec1_create_ensure hc
    obtain ⟨rfl, rfl⟩ := exec1_create_run hc
    rw [created_create, consumed_create]
    exact Effect.add s t hens
  | archive cid =>
    simp only [exec1] at hc
    split at hc
    · cases hc
    rename_i t hl
    split at hc
    · cases hc
    cases hc
    rw [created_exercise, consumed_exercise, created_nil, consumed_nil]
    simpa using Effect.remove hl
  | exercise cid ch =>
    obtain ⟨t, as, hl, hb, rfl⟩ := exec1_exercise_run hc
    rw [created_exercise, consumed_exercise]
    by_cases hcons : Choices.consuming (T := T) ch = true
    · rw [hcons] at hb ⊢
      simp only [ite_true] at hb ⊢
      have e1 := Effect.remove hl
      have e2 := LawfulChoices.body_lawful cid t ch _ _ _ _ _ (State.wf_remove hwf cid) hb
      simpa using Effect.trans hwf e1 e2
    · simp only [Bool.not_eq_true] at hcons
      rw [hcons] at hb ⊢
      simp only [Bool.false_eq_true, ite_false, List.nil_append] at hb ⊢
      exact LawfulChoices.body_lawful cid t ch _ _ _ _ _ hwf hb

/-- Every reachable state is well formed. -/
theorem Reachable.wf {s : State T} (h : Reachable T Ch s) : s.WF := by
  induction h with
  | empty => exact State.wf_empty
  | step c _ hc ih => exact (applyCommit_effect ih hc).wf ih

/-- Every state of a run is well formed. -/
theorem Run.wf {hist : List (Commit T Ch × Action T Ch)} {s : State T} (h : Run T Ch hist s) :
    s.WF := by
  induction h with
  | empty => exact State.wf_empty
  | step c _ hc ih => exact (applyCommit_effect ih hc).wf ih

/-- Every contract on a reachable ledger satisfies its template's `ensure`. -/
theorem Reachable.ensure {s : State T} (h : Reachable T Ch s) :
    ∀ cid t, s.lookup cid = some t → Template.ensure t = true := by
  induction h with
  | empty => intro cid t hl; simp [State.lookup, State.empty] at hl
  | step c hprev hc ih =>
    intro cid t hl
    rcases (applyCommit_effect hprev.wf hc).ensure_of_lookup hl with h | h
    · exact ih _ _ h
    · exact h

end Commits

end Ledger
