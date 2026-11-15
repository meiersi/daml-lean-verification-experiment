import SpliceLean.Stage1.Bodies

/-!
# Stage 1: ownership, and its key lemma (agreed 2026-11-15)

*An owner's holdings change only with that owner's consent, given directly or
through a contract they signed* (EXPERIMENT.md). Prose and rationale:
`docs/stage1-ownership.md`.

**The property: `ownership`** (end of file; pinned). In a commit whose
requester is not `p`, `p`'s balance of every instrument is unchanged, except
when the requester accepts an offer that `p` sent them; then it falls by
exactly the offered amount. A **balance** is the total amount of a party's
holdings in an instrument, locked or not (an offer is a holding of its
sender).

**The key lemma: `balance_change`.** `ownership` is a statement about one
party and only bounds what others' commits do. Its proof needs the stronger,
exact statement: every successful command changes *every* party's balance by
`balanceDelta`, defined by cases on the command and, for exercises, on the
choice (one clause per choice, "what it creates minus what it consumes").
The code itself is analysed once, body by body, in `body_spec`
(`Bodies.lean`); `balance_change` lifts it to commits, and `ownership` then
follows from it and the authorization checks. The same lemma gives supply: summed
over all parties, every exercise changes nothing.
-/

namespace Stage1

open Daml Ledger

/-- **Key lemma for `ownership`.** A valid commit on a reachable ledger changes
every party's balance of every instrument by exactly `balanceDelta`. The
clauses of `balanceDelta` were agreed with the maintainer (2026-11-15,
docs/stage1-ownership.md). -/
theorem balance_change (q : Party) (i : InstrumentId) {s s' : State}
    {c : Commit TestToken Choice} {tx : Action}
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    balance q i s' = balance q i s + balanceDelta s q i c.cmd := by
  rw [balance_eq_weight, balance_eq_weight, balanceDelta_eq_weightDelta]
  exact (applyCommit_weight _ (reachable_wf hs) hc).2

/-! ### Ownership, as a corollary (agreed 2026-11-15) -/

theorem mem_of_subset_single {xs : List Party} {r p : Party} (h : subset xs [r] = true)
    (hp : p ∈ xs) : p = r := by
  simp only [subset, List.all_eq_true, decide_eq_true_eq, List.mem_singleton] at h
  exact h p hp

theorem mem_signatories_of_amountOf {p : Party} {i : InstrumentId} {t : TestToken}
    (h : amountOf p i t ≠ 0) : p ∈ Template.signatories t := by
  cases t with
  | token tok =>
    simp only [amountOf, holdingView?] at h
    split at h
    · rename_i hc; simp [Template.signatories, TestToken.signatories, ← hc.1]
    · exact absurd rfl h
  | tokenTransferOffer o =>
    simp only [amountOf, holdingView?, transferHoldingView] at h
    split at h
    · rename_i hc; simp [Template.signatories, TestToken.signatories, ← hc.1]
    · exact absurd rfl h
  | tokenRules _ => simp [amountOf, holdingView?] at h

/-- **Ownership (Stage 1)**, proved as a corollary of `balance_change`. In a
commit whose requester `r` is not `p`, `p`'s balance of every instrument is
unchanged, except in one case: `r` accepts an offer that `p` sent to `r` in
that instrument, and then `p`'s balance falls by exactly the offered amount. -/
theorem ownership (p : Party) (i : InstrumentId) {s s' : State}
    {c : Commit TestToken Choice} {tx : Action}
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx))
    (hp : c.requester ≠ p) :
    balance p i s' = balance p i s ∨
    ∃ cid actors o, c.cmd = .exercise cid .TransferInstruction_Accept actors ∧
      s.lookup cid = some (.tokenTransferOffer o) ∧
      o.transfer.sender = p ∧ o.transfer.receiver = c.requester ∧ o.transfer.instrumentId = i ∧
      balance p i s' = balance p i s - o.transfer.amount := by
  have hbal := balance_change p i hs hc
  obtain ⟨r, now, cmd⟩ := c
  simp only at hp hbal ⊢
  -- `p`'s balance moves only by `balanceDelta`; show it is zero, except for Accept.
  suffices h : balanceDelta s p i cmd = 0 ∨
      ∃ cid actors o, cmd = .exercise cid .TransferInstruction_Accept actors ∧
        s.lookup cid = some (.tokenTransferOffer o) ∧
        o.transfer.sender = p ∧ o.transfer.receiver = r ∧ o.transfer.instrumentId = i ∧
        balanceDelta s p i cmd = -o.transfer.amount by
    rcases h with h | ⟨cid, actors, o, h1, h2, h3, h4, h5, h6⟩
    · left; rw [hbal, h]; grind
    · right; exact ⟨cid, actors, o, h1, h2, h3, h4, h5, by rw [hbal, h6]; grind⟩
  simp only [applyCommit] at hc
  have single : ∀ {x : Party}, x ∈ [r] → x = r := by simp
  cases cmd with
  | create t =>
    left
    have hauth := exec1_create_ok hc
    simp only [balanceDelta]
    apply Classical.byContradiction; intro hne
    exact hp (single (mem_of_subset hauth (mem_signatories_of_amountOf hne))).symm
  | fetch cid actors => left; simp [balanceDelta]
  | archive cid actors =>
    left
    obtain ⟨t, hl, hsame, hauth⟩ := exec1_archive_ok hc
    simp only [balanceDelta, hl]
    apply Classical.byContradiction; intro hne
    have hsig := mem_signatories_of_amountOf (p := p) (i := i) (t := t) (by grind)
    exact hp (single (mem_of_subset hauth (mem_of_sameParties hsame hsig))).symm
  | exercise cid ch actors =>
    cases ch with
    | TransferFactory_PublicFetch => left; simp [balanceDelta]
    | TransferInstruction_Update => left; simp [balanceDelta]
    | TransferFactory_Transfer => left; simp [balanceDelta]
    | TransferInstruction_Withdraw =>
      left; simp only [balanceDelta]
      split
      all_goals (try simp only [amountOf, holdingView?, transferHoldingView]); all_goals (try grind)
    | TransferInstruction_Reject =>
      left; simp only [balanceDelta]
      split
      all_goals (try simp only [amountOf, holdingView?, transferHoldingView]); all_goals (try grind)
    | TransferInstruction_Accept =>
      obtain ⟨t, hl, hsame, hauth⟩ := exec1_exercise_ok hc
      cases t with
      | tokenTransferOffer o =>
        -- The actors are the receiver, and only `r` authorizes: the receiver is `r`.
        have hrecv : o.transfer.receiver = r :=
          single (mem_of_subset hauth (mem_of_sameParties hsame (by
            simp [Choices.controllers, Choice.controllers])))
        have hnr : ¬ (o.transfer.receiver = p) := by rw [hrecv]; exact hp
        by_cases hsp : o.transfer.sender = p ∧ o.transfer.instrumentId = i
        · right
          refine ⟨cid, actors, o, rfl, hl, hsp.1, hrecv, hsp.2, ?_⟩
          simp only [balanceDelta, hl, amountOf, holdingView?, transferHoldingView]
          simp only [hsp.1, hsp.2, hnr, and_self, ite_true, false_and, ite_false]
          grind
        · left
          simp only [balanceDelta, hl, amountOf, holdingView?, transferHoldingView]
          simp only [hnr, false_and, ite_false]
          split
          · rename_i hc'; exact absurd hc' hsp
          · grind
      | token _ | tokenRules _ => left; simp [balanceDelta, hl]

end Stage1