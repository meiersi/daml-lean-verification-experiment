import SpliceLean.Stage1.Ownership

/-!
# Stage 1: total supply (PROPOSED, awaiting review)

The **supply** of an instrument is the total amount of all holdings of it, by
every owner, locked or not (an open transfer offer counts once, as its
sender's holding).

**The property: `total_supply`.** A commit changes an instrument's supply
only if it is a root `create` or `archive` of a holding of that instrument,
submitted by the instrument's admin; then the supply changes by exactly that
holding's amount. No choice changes supply: transfers, offers, accepts,
rejects and withdrawals only move amounts between holdings.

**The proof** uses the key lemma behind `ownership`, generalised: every
command changes any weighted sum of holdings by `weightDelta`
(`applyCommit_weight`). Supply is the weight that counts the instrument and
ignores the owner. Every exercise clause of `weightDelta` is then zero,
because each choice consumes and creates the same amount of the same
instrument. A root create or archive of a holding needs the signatures of its
signatories, which include the instrument admin, and a commit has a single
requester (DEVIATIONS.md, D9).
-/

namespace Stage1

open Daml Ledger

/-- The amount of instrument `i` that contract `t` holds, whoever owns it:
its holding view's amount if it is a holding of `i`, else zero.
Model: a contract's contribution to supply -/
def supplyOf (i : InstrumentId) (t : TestToken) : Decimal :=
  match holdingView? t with
  | some h => if h.instrumentId = i then h.amount else 0
  | none => 0

/-- The supply of instrument `i` in the ACS: the total amount of all holdings
of `i`, locked or not.
Model: total supply, over the `Holding` interface -/
def supply (i : InstrumentId) (s : State) : Decimal :=
  (s.active.map fun (_, t) => supplyOf i t).sum

/-- The predicate of supply: instrument `i`, any owner.
Model: instance of `weightOf` -/
def ofInstrument (i : InstrumentId) : Party → InstrumentId → Bool :=
  fun _ j => decide (j = i)

theorem supplyOf_eq_weightOf (i : InstrumentId) : supplyOf i = weightOf (ofInstrument i) := by
  funext t
  unfold supplyOf weightOf ofInstrument
  cases holdingView? t <;> simp

theorem supply_eq_weight (i : InstrumentId) (s : State) :
    supply i s = s.sumBy (weightOf (ofInstrument i)) := by
  rw [← supplyOf_eq_weightOf]; rfl

/-- A contract that holds some of `i` is signed by `i`'s admin. -/
theorem admin_mem_signatories_of_supplyOf {i : InstrumentId} {t : TestToken}
    (h : supplyOf i t ≠ 0) : i.admin ∈ Template.signatories t := by
  cases t with
  | token tok =>
    simp only [supplyOf, holdingView?] at h
    split at h
    · rename_i hi; simp [Template.signatories, TestToken.signatories, ← hi]
    · exact absurd rfl h
  | tokenTransferOffer o =>
    simp only [supplyOf, holdingView?, transferHoldingView] at h
    split at h
    · rename_i hi; simp [Template.signatories, TestToken.signatories, ← hi]
    · exact absurd rfl h
  | tokenRules _ => simp [supplyOf, holdingView?] at h

/-- **Total supply (Stage 1), PROPOSED.** A commit on a reachable ledger
leaves the supply of every instrument `i` unchanged, unless it is a root
`create` or `archive` of a holding, submitted by `i`'s admin; then the supply
changes by exactly that holding's amount of `i`. -/
theorem total_supply (i : InstrumentId) {s s' : State}
    {c : Commit TestToken Choice} {tx : Action}
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    supply i s' = supply i s ∨
    c.requester = i.admin ∧
      ((∃ t, c.cmd = .create t ∧ supply i s' = supply i s + supplyOf i t) ∨
       (∃ cid actors t, c.cmd = .archive cid actors ∧ s.lookup cid = some t ∧
          supply i s' = supply i s - supplyOf i t)) := by
  have hw := (applyCommit_weight (ofInstrument i) (reachable_wf hs) hc).2
  rw [← supply_eq_weight, ← supply_eq_weight] at hw
  obtain ⟨r, now, cmd⟩ := c
  simp only [applyCommit] at hc
  simp only at hw ⊢
  have single : ∀ {x : Party}, x ∈ [r] → x = r := by simp
  cases cmd with
  | create t =>
    simp only [weightDelta, ← supplyOf_eq_weightOf] at hw
    by_cases h0 : supplyOf i t = 0
    · left; rw [hw, h0]; grind
    · right
      have hauth := exec1_create_ok hc
      refine ⟨(single (mem_of_subset hauth (admin_mem_signatories_of_supplyOf h0))).symm,
        Or.inl ⟨t, rfl, hw⟩⟩
  | archive cid actors =>
    obtain ⟨t, hl, hsame, hauth⟩ := exec1_archive_ok hc
    simp only [weightDelta, hl, ← supplyOf_eq_weightOf] at hw
    by_cases h0 : supplyOf i t = 0
    · left; rw [hw, h0]; grind
    · right
      refine ⟨(single (mem_of_subset hauth
          (mem_of_sameParties hsame (admin_mem_signatories_of_supplyOf h0)))).symm,
        Or.inr ⟨cid, actors, t, rfl, hl, by rw [hw]; grind⟩⟩
  | fetch cid actors => left; simp only [weightDelta] at hw; rw [hw]; grind
  | exercise cid ch actors =>
    left
    rw [hw]
    cases ch <;> simp only [weightDelta]
    all_goals first
      | grind
      | (split
         · simp only [weightOf, holdingView?, transferHoldingView, ofInstrument]; grind
         · grind)

end Stage1
