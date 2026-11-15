import SpliceLean.Stage1.Holdings

/-!
# Stage 1: what each choice body does

One lemma per choice body, `body_spec`, says everything the properties need
about a successful run, at once:

* the ACS stays well formed (unique ids);
* every weight (balances, supply) changes by exactly `weightDelta`;
* every offer active afterwards was active before, or was created by this
  body, which is then `TransferFactory_Transfer` for exactly that transfer.

`applyCommit_weight` and `reachable_wf` lift it to commits; `ownership`,
`total_supply` and `offer_consent` are proved from these. The helper lemmas
(`*_ok`, `*_lookup`) turn successful runs of the Daml helpers into equations.
-/

namespace Stage1

open Daml Ledger

section
variable {e : Env} {s s' : State} {as : List Action} {P : Party → InstrumentId → Bool}

theorem require_ok {msg : Text} {b : Bool} {u : Unit}
    (h : require msg b e s = .ok (u, s', as)) : b = true ∧ s' = s := by
  unfold require at h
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

theorem fetchHoldingView_ok {hc : HoldingCid} {v : HoldingView}
    (h : fetchHoldingView hc e s = .ok (v, s', as)) :
    s' = s ∧ ∃ t, s.lookup hc.contractId = some t ∧ holdingView? t = some v := by
  cases hc with
  | TokenCid cid =>
    simp only [fetchHoldingView] at h
    obtain ⟨t, s₁, _, _, hf, hr, -⟩ := Update.bind_ok h
    obtain ⟨hl, rfl⟩ := Update.fetch_ok hf
    cases t with
    | token tok =>
      obtain ⟨rfl, rfl, -⟩ := Update.pure_ok hr
      exact ⟨rfl, _, hl, rfl⟩
    | _ => simp at hr
  | TokenTransferOfferCid cid =>
    simp only [fetchHoldingView] at h
    obtain ⟨t, s₁, _, _, hf, hr, -⟩ := Update.bind_ok h
    obtain ⟨hl, rfl⟩ := Update.fetch_ok hf
    cases t with
    | tokenTransferOffer o =>
      obtain ⟨rfl, rfl, -⟩ := Update.pure_ok hr
      exact ⟨rfl, _, hl, rfl⟩
    | _ => simp at hr

theorem archiveHolding_ok {hc : HoldingCid} {u : Unit}
    (h : archiveHolding hc e s = .ok (u, s', as)) :
    ∃ t, s.lookup hc.contractId = some t ∧ s' = s.remove hc.contractId := by
  cases hc <;> exact Update.archive_ok h

/-- A weight that counts an unlocked holding by its view: its amount if
`P` holds of the view's owner and instrument, else zero. The inputs and the
change of a transfer are unlocked holdings.
Model: the weights the input loop's lemmas apply to (balances, supply, free balances) -/
def CountsUnlocked (w : TestToken → Decimal) (P : Party → InstrumentId → Bool) : Prop :=
  ∀ t v, holdingView? t = some v → v.lock = none →
    w t = if P v.owner v.instrumentId then v.amount else 0

theorem countsUnlocked_weightOf (P : Party → InstrumentId → Bool) :
    CountsUnlocked (weightOf P) P :=
  fun _ _ hv _ => weightOf_of_view hv P

/-- The input loop archives unlocked holdings of the sender for the
instrument, and lowers any weight that counts them by their total. -/
theorem consumeInputs_okW {w : TestToken → Decimal} (hw : CountsUnlocked w P)
    {sender : Party} {instr : InstrumentId} :
    ∀ {l : List HoldingCid} {s s' : State} {amts : List Decimal} {as : List Action},
      s.WF → consumeInputs sender instr l e s = .ok (amts, s', as) →
      s'.WF ∧ s'.sumBy w = s.sumBy w - (if P sender instr then amts.sum else 0)
  | [], s, s', amts, as, hwf, h => by
    simp only [consumeInputs] at h
    obtain ⟨rfl, rfl, -⟩ := Update.pure_ok h
    exact ⟨hwf, by simp; grind⟩
  | hc :: l, s, s', amts, as, hwf, h => by
    simp only [consumeInputs] at h
    obtain ⟨v, s₁, _, _, hf, h1, -⟩ := Update.bind_ok h
    obtain ⟨rfl, t, hl, hv⟩ := fetchHoldingView_ok hf
    obtain ⟨_, s₂, _, _, ho, h2, -⟩ := Update.bind_ok h1
    obtain ⟨hown, rfl⟩ := requireMatchExpected_ok ho
    obtain ⟨_, s₃, _, _, hi, h3, -⟩ := Update.bind_ok h2
    obtain ⟨hins, rfl⟩ := requireMatchExpected_ok hi
    obtain ⟨_, s₄, _, _, hk, h4, -⟩ := Update.bind_ok h3
    obtain ⟨hlock, rfl⟩ := requireMatchExpected_ok hk
    obtain ⟨_, s₅, _, _, ha, h5, -⟩ := Update.bind_ok h4
    obtain ⟨t', hl', rfl⟩ := archiveHolding_ok ha
    rw [hl] at hl'
    cases hl'
    obtain ⟨rest, s₆, _, _, hrec, hp, -⟩ := Update.bind_ok h5
    obtain ⟨rfl, rfl, -⟩ := Update.pure_ok hp
    have hwf₁ := State.wf_remove hwf hc.contractId
    obtain ⟨hwf₂, hbal⟩ := consumeInputs_okW hw hwf₁ hrec
    refine ⟨hwf₂, ?_⟩
    rw [hbal, State.sumBy_remove _ hwf hl, hw t v hv hlock, hown, hins]
    simp only [List.sum_cons]
    split <;> grind

/-- `consumeHoldingAmount` lowers any weight that counts unlocked holdings of
the sender and instrument by exactly the transfer amount: the inputs go, the
change comes back. -/
theorem consumeHoldingAmount_okW {w : TestToken → Decimal} (hw : CountsUnlocked w P)
    {sender : Party} {l : List HoldingCid} {amount : Decimal}
    {instr : InstrumentId} {r : Option ContractId} (hwf : s.WF)
    (h : consumeHoldingAmount sender l amount instr e s = .ok (r, s', as)) :
    s'.WF ∧ s'.sumBy w = s.sumBy w - (if P sender instr then amount else 0) := by
  simp only [consumeHoldingAmount] at h
  obtain ⟨amts, s₁, _, _, hc, h1, -⟩ := Update.bind_ok h
  obtain ⟨hwf₁, hbal₁⟩ := consumeInputs_okW hw hwf hc
  split at h1
  · simp at h1
  split at h1
  · rename_i _ h0
    obtain ⟨-, rfl, -⟩ := Update.pure_ok h1
    refine ⟨hwf₁, ?_⟩
    rw [hbal₁]
    split <;> grind
  · rename_i _ h0
    obtain ⟨cid, s₂, _, _, hcr, hp, -⟩ := Update.bind_ok h1
    obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
    obtain ⟨rfl, -⟩ := Update.create_ok hcr
    refine ⟨State.wf_add hwf₁ _, ?_⟩
    rw [State.sumBy_add, hbal₁, hw _ _ rfl rfl]
    split <;> grind

/-- `consumeInputs_okW` for the weights `weightOf P`. -/
theorem consumeInputs_ok {sender : Party} {instr : InstrumentId} {l : List HoldingCid}
    {s s' : State} {amts : List Decimal} {as : List Action}
    (hwf : s.WF) (h : consumeInputs sender instr l e s = .ok (amts, s', as)) :
    s'.WF ∧ s'.sumBy (weightOf P) =
      s.sumBy (weightOf P) - (if P sender instr then amts.sum else 0) :=
  consumeInputs_okW (countsUnlocked_weightOf P) hwf h

/-- `consumeHoldingAmount_okW` for the weights `weightOf P`. -/
theorem consumeHoldingAmount_ok {sender : Party} {l : List HoldingCid} {amount : Decimal}
    {instr : InstrumentId} {r : Option ContractId} (hwf : s.WF)
    (h : consumeHoldingAmount sender l amount instr e s = .ok (r, s', as)) :
    s'.WF ∧ s'.sumBy (weightOf P) =
      s.sumBy (weightOf P) - (if P sender instr then amount else 0) :=
  consumeHoldingAmount_okW (countsUnlocked_weightOf P) hwf h

end


section
variable {e : Env} {s s' : State} {as : List Action}

/-- The input loop only archives: whatever is active after it was active
before. -/
theorem consumeInputs_lookup {sender : Party} {instr : InstrumentId} :
    ∀ {l : List HoldingCid} {s s' : State} {amts : List Decimal} {as : List Action},
      consumeInputs sender instr l e s = .ok (amts, s', as) →
      ∀ (cid : ContractId) (t : TestToken), s'.lookup cid = some t → s.lookup cid = some t
  | [], s, s', amts, as, h => by
    simp only [consumeInputs] at h
    obtain ⟨-, rfl, -⟩ := Update.pure_ok h
    exact fun _ _ => id
  | hc :: l, s, s', amts, as, h => by
    simp only [consumeInputs] at h
    obtain ⟨v, s₁, _, _, hf, h1, -⟩ := Update.bind_ok h
    obtain ⟨rfl, -⟩ := fetchHoldingView_ok hf
    obtain ⟨_, s₂, _, _, ho, h2, -⟩ := Update.bind_ok h1
    obtain ⟨-, rfl⟩ := requireMatchExpected_ok ho
    obtain ⟨_, s₃, _, _, hi, h3, -⟩ := Update.bind_ok h2
    obtain ⟨-, rfl⟩ := requireMatchExpected_ok hi
    obtain ⟨_, s₄, _, _, hk, h4, -⟩ := Update.bind_ok h3
    obtain ⟨-, rfl⟩ := requireMatchExpected_ok hk
    obtain ⟨_, s₅, _, _, ha, h5, -⟩ := Update.bind_ok h4
    obtain ⟨_, -, rfl⟩ := archiveHolding_ok ha
    obtain ⟨_, s₆, _, _, hrec, hp, -⟩ := Update.bind_ok h5
    obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
    intro cid t hl
    exact State.lookup_remove (consumeInputs_lookup hrec cid t hl)

/-- `consumeHoldingAmount` creates no offers: an offer active after it was
active before. -/
theorem consumeHoldingAmount_lookup {sender : Party} {l : List HoldingCid} {amount : Decimal}
    {instr : InstrumentId} {r : Option ContractId}
    (h : consumeHoldingAmount sender l amount instr e s = .ok (r, s', as))
    {cid : ContractId} {o : TokenTransferOffer}
    (hl : s'.lookup cid = some (.tokenTransferOffer o)) :
    s.lookup cid = some (.tokenTransferOffer o) := by
  simp only [consumeHoldingAmount] at h
  obtain ⟨amts, s₁, _, _, hc, h1, -⟩ := Update.bind_ok h
  have back := consumeInputs_lookup hc
  split at h1
  · simp at h1
  split at h1
  · obtain ⟨-, rfl, -⟩ := Update.pure_ok h1
    exact back _ _ hl
  · obtain ⟨_, s₂, _, _, hcr, hp, -⟩ := Update.bind_ok h1
    obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
    obtain ⟨rfl, -⟩ := Update.create_ok hcr
    rcases State.lookup_add hl with hl' | ⟨-, h'⟩
    · exact back _ _ hl'
    · cases h'

end


/-- Offers active after a body ran were active before, or the body created
them, and then it is `TransferFactory_Transfer` for exactly that transfer,
with the transfer's instrument admin as the expected admin.
Model: the offer part of a body's specification -/
def OffersFrom (ch : Choice) (s s₂ : State) (as : List Action) : Prop :=
  ∀ cid o, s₂.lookup cid = some (.tokenTransferOffer o) →
    s.lookup cid = some (.tokenTransferOffer o) ∨
    (Action.create cid (.tokenTransferOffer o) ∈ Action.nodes.nodesOf as ∧
      ch = .TransferFactory_Transfer o.transfer.instrumentId.admin o.transfer)

/-- **What each choice body does.** From the input contract's lookup and a
successful run of the body: the ACS stays well formed, every weight changes
by `weightDelta`, and new offers come only from `TransferFactory_Transfer`. -/
theorem body_spec {s s₂ : State} {cid : ContractId} {t : TestToken} {ch : Choice} {e : Env}
    {as : List Action} (hwf : s.WF) (hl : s.lookup cid = some t)
    (hb : Choice.body cid t ch e (if Choice.consuming ch then s.remove cid else s) = .ok ((), s₂, as)) :
    s₂.WF ∧
    (∀ P, s₂.sumBy (weightOf P) = s.sumBy (weightOf P) + weightDelta P s (.exercise cid ch)) ∧
    OffersFrom ch s s₂ as := by
  cases ch with
  | TransferFactory_PublicFetch expectedAdmin actor =>
    cases t with
    | tokenRules r =>
      simp [Choice.body, Choice.consuming, TokenRules.transferFactory_publicFetch] at hb
      obtain ⟨rfl, -⟩ := hb
      exact ⟨hwf, fun P => by simp only [weightDelta]; grind, fun _ _ h => Or.inl h⟩
    | _ => simp [Choice.body] at hb
  | TransferInstruction_Withdraw | TransferInstruction_Reject | TransferInstruction_Accept =>
    cases t with
    | tokenTransferOffer o =>
      simp only [Choice.body, Choice.consuming, ite_true,
        TokenTransferOffer.transferInstruction_withdraw,
        TokenTransferOffer.transferInstruction_reject,
        TokenTransferOffer.transferInstruction_accept] at hb
      obtain ⟨r, s₁, _, _, hr, hp, -⟩ := Update.bind_ok hb
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
      obtain ⟨_, s₁', _, _, hc, hp', -⟩ := Update.bind_ok hr
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
      obtain ⟨rfl, -⟩ := Update.create_ok hc
      refine ⟨State.wf_add (State.wf_remove hwf cid) _, fun P => ?_, fun cid' o' h => ?_⟩
      · simp only [State.sumBy_add, State.sumBy_remove _ hwf hl, weightDelta, hl]
        grind
      · rcases State.lookup_add h with h' | ⟨-, h'⟩
        · exact Or.inl (State.lookup_remove h')
        · cases h'
    | _ => simp [Choice.body] at hb
  | TransferInstruction_Update extraActors =>
    cases t with
    | tokenTransferOffer o =>
      simp only [Choice.body, TokenTransferOffer.transferInstruction_update] at hb
      obtain ⟨_, _, _, _, hr, -, -⟩ := Update.bind_ok hb
      simp at hr
    | _ => simp [Choice.body] at hb
  | TransferFactory_Transfer expectedAdmin transfer =>
    cases t with
    | tokenRules r =>
      simp only [Choice.body, Choice.consuming, Bool.false_eq_true, ite_false] at hb
      obtain ⟨_, s₁, as₁, _, hx, hp, has⟩ := Update.bind_ok hb
      obtain ⟨-, rfl, rfl⟩ := Update.pure_ok hp
      simp only [TokenRules.transferFactory_transfer] at hx
      obtain ⟨_, _, a1, b1, h1, h2, rfl⟩ := Update.bind_ok hx
      obtain ⟨hexp, rfl⟩ := requireMatchExpected_ok h1
      obtain ⟨_, _, a2, b2, h3, h4, rfl⟩ := Update.bind_ok h2
      obtain ⟨hadm, rfl⟩ := require_ok h3
      obtain ⟨_, _, a3, b3, h5, h6, rfl⟩ := Update.bind_ok h4
      obtain ⟨-, rfl⟩ := require_ok h5
      obtain ⟨_, _, a4, b4, h7, h8, rfl⟩ := Update.bind_ok h6
      have := assertDeadlineExceeded_ok h7; subst this
      obtain ⟨_, _, a5, b5, h9, h10, rfl⟩ := Update.bind_ok h8
      have := assertWithinDeadline_ok h9; subst this
      obtain ⟨_, s₂', a6, b6, h11, h12, rfl⟩ := Update.bind_ok h10
      have hwf₂ := (consumeHoldingAmount_ok (P := fun _ _ => false) hwf h11).1
      have hbal₂ := fun P => (consumeHoldingAmount_ok (P := P) hwf h11).2
      split at h12
      · obtain ⟨_, _, a7, b7, hcr, hp', rfl⟩ := Update.bind_ok h12
        obtain ⟨-, rfl, rfl⟩ := Update.pure_ok hp'
        obtain ⟨rfl, -⟩ := Update.create_ok hcr
        refine ⟨State.wf_add hwf₂ _, fun P => ?_, fun cid' o' h => ?_⟩
        · rw [State.sumBy_add, hbal₂]
          simp only [weightDelta, weightOf, holdingView?, transferHoldingView]
          split <;> grind
        · rcases State.lookup_add h with h' | ⟨-, h'⟩
          · exact Or.inl (consumeHoldingAmount_lookup h11 h')
          · cases h'
      · obtain ⟨_, _, a7, b7, hcr, hp', rfl⟩ := Update.bind_ok h12
        obtain ⟨-, rfl, rfl⟩ := Update.pure_ok hp'
        obtain ⟨rfl, rfl, rfl, -⟩ := Update.create_ok hcr
        refine ⟨State.wf_add hwf₂ _, fun P => ?_, fun cid' o' h => ?_⟩
        · rw [State.sumBy_add, hbal₂]
          simp only [weightDelta, weightOf, holdingView?, transferHoldingView]
          split <;> grind
        · rcases State.lookup_add h with h' | ⟨rfl, h'⟩
          · exact Or.inl (consumeHoldingAmount_lookup h11 h')
          · cases h'
            right
            refine ⟨?_, by simp only [beq_iff_eq] at hadm; rw [hexp, hadm]⟩
            rw [has]
            simp [nodesOf_append, Action.nodes, Action.nodes.nodesOf]
    | _ => simp [Choice.body] at hb

/-- One commit: it preserves well-formedness and changes every weight by
`weightDelta`. -/
theorem applyCommit_weight (P : Party → InstrumentId → Bool) {s s' : State}
    {c : Commit TestToken Choice} {tx : Action}
    (hwf : s.WF) (hc : applyCommit s c = .ok (s', tx)) :
    s'.WF ∧ s'.sumBy (weightOf P) = s.sumBy (weightOf P) + weightDelta P s c.cmd := by
  obtain ⟨r, now, cmd⟩ := c
  cases cmd with
  | create t =>
    simp only [applyCommit, exec1] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    exact ⟨State.wf_add hwf t, by simp only [State.sumBy_add, weightDelta]⟩
  | archive cid =>
    simp only [applyCommit, exec1] at hc
    split at hc
    · cases hc
    rename_i t hl
    split at hc
    · cases hc
    cases hc
    refine ⟨State.wf_remove hwf cid, ?_⟩
    simp only [State.sumBy_remove _ hwf hl, weightDelta, hl]
    grind
  | exercise cid ch =>
    simp only [applyCommit, exec1] at hc
    split at hc
    · cases hc
    rename_i t hl
    split at hc
    · cases hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    rename_i hb
    cases hc
    exact ⟨(body_spec hwf hl hb).1, (body_spec hwf hl hb).2.1 P⟩

/-- Every reachable state is well formed. -/
theorem reachable_wf {s : State} (h : Reachable TestToken Choice s) : s.WF := by
  induction h with
  | empty => exact State.wf_empty
  | step c _ hc ih => exact (applyCommit_weight (fun _ _ => false) ih hc).1

end Stage1
