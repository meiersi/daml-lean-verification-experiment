import SpliceLean.LedgerEffect

/-!
# Daml helpers used by the token code

Mirrors of small Daml standard-library and token-standard-utils helpers
(`require`, `requireMatchExpected`, the deadline assertions), generic in the
templates and choices, with the lemmas that turn a successful run of each
into an equation. Moved here from Stage 1 so that every stage reuses them.
-/

namespace Daml

open Ledger

section
variable {T Ch : Type}

/-- Fail with the same message as U's `require` unless the condition holds.
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Choices.daml:L58-L60 -/
def require (msg : Text) (invariant : Bool) : Ledger.Update T Ch Unit :=
  if invariant then pure ()
  else Ledger.Update.fail ("The requirement '" ++ msg ++ "' was not met.")

/-- U's `requireMatchExpected (desc, actual) expected`. The message is the
first line of U's; the shown values are omitted (DEVIATIONS.md, D11).
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Choices.daml:L127-L128 -/
def requireMatchExpected {α : Type} [DecidableEq α] (desc : Text) (actual expected : α) :
    Ledger.Update T Ch Unit :=
  if actual = expected then pure ()
  else Ledger.Update.fail ("'" ++ desc ++ "' is not equal to 'expected value'.")

/-- U's `require' (desc1, v1) (descFailure, predicate) (desc2, v2)`, with the
predicate already applied. The message is the first line of U's; the shown
values are omitted (DEVIATIONS.md, D11).
Daml: splice/token-standard/splice-token-standard-utils/daml/Splice/TokenStandard/Utils/Internal/Choices.daml:L73-L79 -/
def require' (desc1 descFailure desc2 : Text) (holds : Bool) : Ledger.Update T Ch Unit :=
  if holds then pure ()
  else Ledger.Update.fail ("'" ++ desc1 ++ "' " ++ descFailure ++ " '" ++ desc2 ++ "'.")

/-- `assertDeadlineExceeded`: fail unless the ledger time is at or after the
deadline.
Daml: daml/sdk/compiler/damlc/daml-stdlib-src/DA/Assert.daml:L78-L86 -/
def assertDeadlineExceeded (name : Text) (deadline : Time) : Ledger.Update T Ch Unit := do
  let exceeded ← Ledger.Update.isLedgerTimeGE deadline
  if exceeded then pure ()
  else Ledger.Update.fail ("Ledger time is strictly before deadline '" ++ name ++ "'")

/-- `assertWithinDeadline`: fail if the ledger time is at or after the
deadline.
Daml: daml/sdk/compiler/damlc/daml-stdlib-src/DA/Assert.daml:L66-L74 -/
def assertWithinDeadline (name : Text) (deadline : Time) : Ledger.Update T Ch Unit := do
  let exceeded ← Ledger.Update.isLedgerTimeGE deadline
  if exceeded then Ledger.Update.fail ("Ledger time is at or past deadline '" ++ name ++ "'")
  else pure ()

end

section
variable {T Ch : Type} {e : Env} {s s' : Ledger.State T} {as : List (Ledger.Action T Ch)}

theorem require_ok {msg : Text} {b : Bool} {u : Unit}
    (h : require msg b e s = .ok (u, s', as)) : b = true ∧ s' = s := by
  unfold require at h
  split at h
  · rename_i hb; exact ⟨hb, (Update.pure_ok h).2.1⟩
  · simp at h

theorem require'_ok {d1 df d2 : Text} {b : Bool} {u : Unit}
    (h : require' d1 df d2 b e s = .ok (u, s', as)) : b = true ∧ s' = s := by
  unfold require' at h
  split at h
  · rename_i hb; exact ⟨hb, (Update.pure_ok h).2.1⟩
  · simp at h

theorem requireMatchExpected_ok {α : Type} [DecidableEq α] {desc : Text} {a b : α} {u : Unit}
    (h : requireMatchExpected desc a b e s = .ok (u, s', as)) : a = b ∧ s' = s := by
  unfold requireMatchExpected at h
  split at h
  · rename_i hab; exact ⟨hab, (Update.pure_ok h).2.1⟩
  · simp at h

theorem assertDeadlineExceeded_ok {name : Text} {t : Time} {u : Unit}
    (h : assertDeadlineExceeded name t e s = .ok (u, s', as)) : s' = s := by
  unfold assertDeadlineExceeded at h
  obtain ⟨b, s₁, _, _, hg, hr, -⟩ := Update.bind_ok h
  simp only [Update.isLedgerTimeGE, Except.ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨-, rfl, -⟩ := hg
  split at hr
  · exact (Update.pure_ok hr).2.1
  · simp at hr

theorem assertWithinDeadline_ok {name : Text} {t : Time} {u : Unit}
    (h : assertWithinDeadline name t e s = .ok (u, s', as)) : s' = s := by
  unfold assertWithinDeadline at h
  obtain ⟨b, s₁, _, _, hg, hr, -⟩ := Update.bind_ok h
  simp only [Update.isLedgerTimeGE, Except.ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨-, rfl, -⟩ := hg
  split at hr
  · simp at hr
  · exact (Update.pure_ok hr).2.1

end

section
variable {T Ch : Type} [Template T]

theorem lawful_require (msg : Text) (b : Bool) : (require msg b : Ledger.Update T Ch Unit).Lawful := by
  unfold require; lawful

theorem lawful_require' (d1 df d2 : Text) (b : Bool) :
    (require' d1 df d2 b : Ledger.Update T Ch Unit).Lawful := by
  unfold require'; lawful

theorem lawful_requireMatchExpected {α : Type} [DecidableEq α] (desc : Text) (a b : α) :
    (requireMatchExpected desc a b : Ledger.Update T Ch Unit).Lawful := by
  unfold requireMatchExpected; lawful

theorem lawful_assertDeadlineExceeded (name : Text) (t : Time) :
    (assertDeadlineExceeded name t : Ledger.Update T Ch Unit).Lawful := by
  unfold assertDeadlineExceeded; lawful

theorem lawful_assertWithinDeadline (name : Text) (t : Time) :
    (assertWithinDeadline name t : Ledger.Update T Ch Unit).Lawful := by
  unfold assertWithinDeadline; lawful

end

end Daml
