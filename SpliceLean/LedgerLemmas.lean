import SpliceLean.Ledger

/-!
# Lemmas about the ledger model

Facts about the ACS that hold whatever the templates are:

* `State.WF`: contract ids in the ACS are unique and below `nextId`. Every
  reachable state satisfies it, provided the choice bodies preserve it.
* `State.sumBy`: a sum over the ACS (a balance is one), and how `add` and
  `remove` change it.
-/

namespace Ledger

variable {T : Type}

/-- The ACS is well formed: its contract ids are unique, and all below the
next fresh id.
Model: invariant of reachable states (ids are fresh, DEVIATIONS.md D3) -/
def State.WF (s : State T) : Prop :=
  (s.active.map (·.1)).Nodup ∧ ∀ e ∈ s.active, e.1 < s.nextId

/-- The sum of `f` over the active contracts.
Model: sums over the ACS, such as balances -/
def State.sumBy (f : T → Rat) (s : State T) : Rat :=
  (s.active.map fun e => f e.2).sum

namespace State

theorem wf_empty : (State.empty : State T).WF := by
  simp [WF, empty]

theorem wf_add {s : State T} (h : s.WF) (t : T) : (s.add t).2.WF := by
  obtain ⟨hnd, hlt⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [add, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact Nat.ne_of_lt (hlt e he)
  · intro e he
    simp only [add, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl
    · exact Nat.lt_succ_of_lt (hlt e he)
    · exact Nat.lt_succ_self _

theorem wf_remove {s : State T} (h : s.WF) (cid : ContractId) : (s.remove cid).WF := by
  obtain ⟨hnd, hlt⟩ := h
  refine ⟨?_, ?_⟩
  · exact hnd.sublist ((List.filter_sublist).map _)
  · intro e he
    exact hlt e (List.mem_filter.mp he).1

theorem sumBy_add (f : T → Rat) (s : State T) (t : T) :
    (s.add t).2.sumBy f = s.sumBy f + f t := by
  simp [add, sumBy, List.sum_append]
  grind

/-- Removing an entry from a list with unique keys subtracts its value once. -/
theorem sum_filter_ne (f : T → Rat) (cid : ContractId) (t : T) :
    ∀ (l : List (ContractId × T)), (l.map (·.1)).Nodup → l.lookup cid = some t →
      ((l.filter (·.1 != cid)).map fun e => f e.2).sum = (l.map fun e => f e.2).sum - f t
  | [], _, h => by simp [List.lookup] at h
  | (k, v) :: l, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hk : cid = k
    · subst hk
      simp only [List.lookup, BEq.rfl, Option.some.injEq] at h
      subst h
      have hl : l.filter (·.1 != cid) = l := by
        rw [List.filter_eq_self]
        intro e he
        have : e.1 ≠ cid := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem (f := (·.1)) he)
        simpa using this
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, hl,
        List.map_cons, List.sum_cons]
      grind
    · have hk' : (cid == k) = false := by simpa using hk
      simp only [List.lookup, hk'] at h
      have ih := sum_filter_ne f cid t l hnd.2 h
      have hne : ((k, v).1 != cid) = true := by simpa using Ne.symm hk
      simp only [List.filter_cons, hne, ite_true, List.map_cons, List.sum_cons, ih]
      grind

theorem sumBy_remove (f : T → Rat) {s : State T} (h : s.WF) {cid : ContractId} {t : T}
    (hl : s.lookup cid = some t) :
    (s.remove cid).sumBy f = s.sumBy f - f t :=
  sum_filter_ne f cid t s.active h.1 hl

end State

namespace Update

variable {Ch α β : Type}

@[simp] theorem pure_run (a : α) (e : Env) (s : State T) :
    (pure a : Update T Ch α) e s = .ok (a, s, []) := rfl

@[simp] theorem bind_run (m : Update T Ch α) (f : α → Update T Ch β) (e : Env) (s : State T) :
    (m >>= f) e s = match m e s with
      | .error err => .error err
      | .ok (a, s₁, as₁) => match f a e s₁ with
        | .error err => .error err
        | .ok (b, s₂, as₂) => .ok (b, s₂, as₁ ++ as₂) := rfl

theorem bind_ok {m : Update T Ch α} {f : α → Update T Ch β} {e : Env} {s s₂ : State T}
    {b : β} {as : List (Action T Ch)} (h : (m >>= f) e s = .ok (b, s₂, as)) :
    ∃ a s₁ as₁ as₂, m e s = .ok (a, s₁, as₁) ∧ f a e s₁ = .ok (b, s₂, as₂) ∧ as = as₁ ++ as₂ := by
  simp only [bind_run] at h
  split at h
  · cases h
  rename_i a s₁ as₁ hm
  split at h
  · cases h
  rename_i b' s₂' as₂ hf
  cases h
  exact ⟨a, s₁, as₁, as₂, hm, hf, rfl⟩

theorem pure_ok {a b : α} {e : Env} {s s' : State T} {as : List (Action T Ch)}
    (h : (pure a : Update T Ch α) e s = .ok (b, s', as)) : b = a ∧ s' = s ∧ as = [] := by
  simp only [pure_run, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

@[simp] theorem fail_run (msg : Daml.Text) (e : Env) (s : State T) :
    (fail msg : Update T Ch α) e s = .error msg := rfl

variable [Template T]

theorem create_ok {t : T} {e : Env} {s s' : State T} {cid : ContractId} {as : List (Action T Ch)}
    (h : (create t : Update T Ch ContractId) e s = .ok (cid, s', as)) :
    s' = (s.add t).2 ∧ cid = s.nextId ∧ as = [.create s.nextId t] ∧
      Template.ensure t = true ∧ subset (Template.signatories t) e.authorizers = true := by
  simp only [create] at h
  split at h
  · cases h
  rename_i hens
  split at h
  · cases h
  split at h
  · cases h
  rename_i hsub
  cases h
  simp_all [State.add]

theorem fetch_ok {cid : ContractId} {e : Env} {s s' : State T} {t : T} {as : List (Action T Ch)}
    (h : (fetch cid : Update T Ch T) e s = .ok (t, s', as)) :
    s.lookup cid = some t ∧ s' = s := by
  simp only [fetch] at h
  split at h
  · rename_i t' hl
    split at h
    · cases h
    cases h
    exact ⟨hl, rfl⟩
  · cases h

theorem archive_ok {cid : ContractId} {e : Env} {s s' : State T} {u : Unit} {as : List (Action T Ch)}
    (h : (archive cid : Update T Ch Unit) e s = .ok (u, s', as)) :
    ∃ t, s.lookup cid = some t ∧ s' = s.remove cid := by
  simp only [archive] at h
  split at h
  · rename_i t hl
    split at h
    · cases h
    cases h
    exact ⟨t, hl, rfl⟩
  · cases h

end Update

end Ledger
