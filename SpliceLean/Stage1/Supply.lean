import SpliceLean.Stage1.Ownership

/-!
# Stage 1: total supply (agreed 2026-11-15)

The **supply** of an instrument is the total amount of all holdings of it, by
every owner, locked or not (an open transfer offer counts once, as its
sender's holding).

**The property: `total_supply`.** A commit changes an instrument's supply
only if it is a root `create` or `archive` of a holding of that instrument
owned by the instrument's admin, submitted by that admin; then the supply
changes by exactly that holding's amount. No choice changes supply: transfers, offers, accepts,
rejects and withdrawals only move amounts between holdings.

**The proof** uses the key lemma behind `ownership`, generalised: every
command changes any weighted sum of holdings by `weightDelta`
(`applyCommit_weight`). Supply is the weight that counts the instrument and
ignores the owner. Every exercise clause of `weightDelta` is then zero,
because each choice consumes and creates the same amount of the same
instrument. A root create or archive of a holding needs the signatures of its
signatories, the owner and the instrument admin, and a commit has a single
requester (DEVIATIONS.md, D9): so the requester, the admin and the owner are
one party. Minting and burning touch only the admin's own holdings.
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

/-- A holding is signed by its owner and by its instrument's admin. -/
theorem signatories_of_view {t : TestToken} {h : HoldingView} (hv : holdingView? t = some h) :
    h.owner ∈ Template.signatories t ∧ h.instrumentId.admin ∈ Template.signatories t := by
  cases t with
  | token tok =>
    simp only [holdingView?, Option.some.injEq] at hv; subst hv
    simp [Template.signatories, TestToken.signatories]
  | tokenTransferOffer o =>
    simp only [holdingView?, Option.some.injEq] at hv; subst hv
    simp [Template.signatories, TestToken.signatories, transferHoldingView]
  | tokenRules _ => simp [holdingView?] at hv

/-- A contract that holds some of `i` is a holding of `i`, and holds its
view's amount. -/
theorem view_of_supplyOf {i : InstrumentId} {t : TestToken} (h0 : supplyOf i t ≠ 0) :
    ∃ h, holdingView? t = some h ∧ h.instrumentId = i ∧ supplyOf i t = h.amount := by
  unfold supplyOf at h0 ⊢
  cases hv : holdingView? t with
  | none => simp [hv] at h0
  | some h =>
    simp only [hv] at h0 ⊢
    by_cases hi : h.instrumentId = i
    · exact ⟨h, rfl, hi, by simp [hi]⟩
    · simp [hi] at h0

/-- A contract that holds some of `i` is signed by `i`'s admin. -/
theorem admin_mem_signatories_of_supplyOf {i : InstrumentId} {t : TestToken}
    (h : supplyOf i t ≠ 0) : i.admin ∈ Template.signatories t := by
  obtain ⟨h, hv, rfl, -⟩ := view_of_supplyOf h
  exact (signatories_of_view hv).2

/-- With a single requester `r`: a holding of `i` whose signatories `r`
authorizes is owned by `i`'s admin, and `r` is that admin. -/
theorem admin_owner_of_auth {i : InstrumentId} {t : TestToken} {h : HoldingView} {r : Party}
    (hauth : subset (Template.signatories t) [r] = true) (hv : holdingView? t = some h)
    (hi : h.instrumentId = i) : r = i.admin ∧ h.owner = i.admin := by
  obtain ⟨ho, ha⟩ := signatories_of_view hv
  have ho' := mem_of_subset_single hauth ho
  have ha' := mem_of_subset_single hauth ha
  subst hi
  exact ⟨ha'.symm, ho'.trans ha'.symm⟩

/-- **Total supply (Stage 1).** A commit on a reachable ledger
leaves the supply of every instrument `i` unchanged, unless it is a root
`create` or `archive` of a holding of `i` owned by `i`'s admin, submitted by
that admin; then the supply changes by exactly that holding's amount. -/
theorem total_supply (i : InstrumentId) {s s' : State}
    {c : Commit TestToken Choice} {tx : Action}
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    supply i s' = supply i s ∨
    c.requester = i.admin ∧ ∃ h : HoldingView, h.instrumentId = i ∧ h.owner = i.admin ∧
      ((∃ t, c.cmd = .create t ∧ holdingView? t = some h ∧
          supply i s' = supply i s + h.amount) ∨
       (∃ cid t, c.cmd = .archive cid ∧ s.lookup cid = some t ∧ holdingView? t = some h ∧
          supply i s' = supply i s - h.amount)) := by
  have hw := (applyCommit_weight (ofInstrument i) (reachable_wf hs) hc).2
  rw [← supply_eq_weight, ← supply_eq_weight] at hw
  obtain ⟨r, now, cmd⟩ := c
  simp only [applyCommit] at hc
  simp only at hw ⊢
  cases cmd with
  | create t =>
    simp only [weightDelta, ← supplyOf_eq_weightOf] at hw
    by_cases h0 : supplyOf i t = 0
    · left; rw [hw, h0]; grind
    · right
      obtain ⟨h, hv, hi, hamt⟩ := view_of_supplyOf h0
      obtain ⟨hr, ho⟩ := admin_owner_of_auth (exec1_create_ok hc) hv hi
      exact ⟨hr, h, hi, ho, Or.inl ⟨t, rfl, hv, by rw [hw, hamt]⟩⟩
  | archive cid =>
    obtain ⟨t, hl, hauth⟩ := exec1_archive_ok hc
    simp only [weightDelta, hl, ← supplyOf_eq_weightOf] at hw
    by_cases h0 : supplyOf i t = 0
    · left; rw [hw, h0]; grind
    · right
      obtain ⟨h, hv, hi, hamt⟩ := view_of_supplyOf h0
      obtain ⟨hr, ho⟩ := admin_owner_of_auth hauth hv hi
      exact ⟨hr, h, hi, ho, Or.inr ⟨cid, t, rfl, hl, hv, by rw [hw, hamt]; grind⟩⟩
  | exercise cid ch =>
    left
    rw [hw]
    cases ch <;> simp only [weightDelta]
    all_goals first
      | grind
      | (split
         · simp only [weightOf, holdingView?, transferHoldingView, ofInstrument]; grind
         · grind)

end Stage1
