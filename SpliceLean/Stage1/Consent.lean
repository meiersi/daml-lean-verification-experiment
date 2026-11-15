import SpliceLean.Stage1.Supply

/-!
# Stage 1: consent to offers (agreed 2026-11-15)

`ownership` says that in a commit by someone else, `p`'s balance falls only
when the requester accepts an offer from `p`. It does not say that `p` ever
agreed to that offer: in an arbitrary state an offer from `p` could simply be
there. This property closes the gap, over the history of the ledger.

**The property: `offer_consent`.** Every active `TokenTransferOffer` was
created by a commit that its sender submitted, and that commit named exactly
the offer's transfer: either it created the offer directly, or it instructed
that transfer through the factory (`TransferFactory_Transfer`), which checked
the deadlines at that time.

Together with `ownership`: whenever someone else's commit lowers `p`'s
balance, it accepts an offer whose transfer (receiver, amount, instrument)
`p` itself submitted earlier.
-/

namespace Stage1

open Daml Ledger

/-- The commit `c`, with its transaction `tx`, created the contract `t` under
the id `cid`: a Create node for it is in the transaction.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L61-L68 -/
def Creates (tx : Action) (cid : ContractId) (t : TestToken) : Prop :=
  Action.create cid t ∈ tx.nodes

/-- The command names the transfer `transfer` and the sender's consent to it:
it is a direct create of the offer for it, or the factory choice instructing
it.
Model: the two ways a commit can ask for an offer -/
def NamesTransfer (cmd : Cmd) (transfer : Transfer) : Prop :=
  cmd = .create (.tokenTransferOffer { transfer }) ∨
  ∃ rulesCid expectedAdmin actors,
    cmd = .exercise rulesCid (.TransferFactory_Transfer expectedAdmin transfer) actors

/-! ### Proof -/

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

theorem creates_exercise_iff {cid₀ cid : ContractId} {t₀ t : TestToken} {ch : ChoiceRef Choice}
    {actors : List Party} {consuming : Bool} {as : List Action} :
    Creates (.exercise cid₀ t₀ ch actors consuming as) cid t ↔
      Action.create cid t ∈ Action.nodes.nodesOf as := by
  simp [Creates, Action.nodes]

/-- One commit: an offer active after it was active before, or was created by
it, with the requester as its sender and a command naming its transfer. -/
theorem step_offer {s s' : State} {c : Commit TestToken Choice} {tx : Action}
    (hc : applyCommit s c = .ok (s', tx)) {cid : ContractId} {o : TokenTransferOffer}
    (hl : s'.lookup cid = some (.tokenTransferOffer o)) :
    s.lookup cid = some (.tokenTransferOffer o) ∨
      (Creates tx cid (.tokenTransferOffer o) ∧ c.requester = o.transfer.sender ∧
        NamesTransfer c.cmd o.transfer) := by
  obtain ⟨r, now, cmd⟩ := c
  simp only [applyCommit] at hc
  simp only
  have single : ∀ {x : Party}, x ∈ [r] → x = r := by simp
  cases cmd with
  | create t =>
    have hauth := exec1_create_ok hc
    obtain ⟨rfl, rfl⟩ := exec1_create_run hc
    rcases State.lookup_add hl with hl' | ⟨rfl, rfl⟩
    · exact Or.inl hl'
    · right
      refine ⟨by simp [Creates, Action.nodes], ?_, Or.inl rfl⟩
      exact (single (mem_of_subset hauth (by
        simp [Template.signatories, TestToken.signatories]))).symm
  | fetch cid' actors =>
    obtain rfl := exec1_fetch_run hc
    exact Or.inl hl
  | archive cid' actors =>
    obtain rfl := exec1_archive_run hc
    exact Or.inl (State.lookup_remove hl)
  | exercise cid' ch actors =>
    obtain ⟨t', hl₁, hsame, hauth⟩ := exec1_exercise_ok hc
    obtain ⟨t, as, hl₀, hb, rfl⟩ := exec1_exercise_run hc
    obtain rfl : t = t' := Option.some.inj (hl₀.symm.trans hl₁)
    cases ch with
    | TransferFactory_PublicFetch =>
      cases t with
      | tokenRules _ =>
        simp [Choices.body, Choice.body, Choices.consuming, Choice.consuming,
          TokenRules.transferFactory_publicFetch] at hb
        obtain ⟨rfl, -⟩ := hb
        exact Or.inl hl
      | _ => simp [Choices.body, Choice.body] at hb
    | TransferInstruction_Update =>
      cases t with
      | tokenTransferOffer _ =>
        simp only [Choices.body, Choice.body, TokenTransferOffer.transferInstruction_update] at hb
        obtain ⟨_, _, _, _, hr, -, -⟩ := Update.bind_ok hb
        simp at hr
      | _ => simp [Choices.body, Choice.body] at hb
    | TransferInstruction_Withdraw | TransferInstruction_Reject | TransferInstruction_Accept =>
      cases t with
      | tokenTransferOffer _ =>
        simp only [Choices.body, Choice.body, Choices.consuming, Choice.consuming, ite_true,
          TokenTransferOffer.transferInstruction_withdraw,
          TokenTransferOffer.transferInstruction_reject,
          TokenTransferOffer.transferInstruction_accept] at hb
        obtain ⟨_, _, _, _, hr, hp, -⟩ := Update.bind_ok hb
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
        obtain ⟨_, _, _, _, hcr, hp', -⟩ := Update.bind_ok hr
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
        obtain ⟨rfl, -⟩ := Update.create_ok hcr
        rcases State.lookup_add hl with hl' | ⟨-, h'⟩
        · exact Or.inl (State.lookup_remove hl')
        · cases h'
      | _ => simp [Choices.body, Choice.body] at hb
    | TransferFactory_Transfer expectedAdmin transfer =>
      cases t with
      | tokenRules rules =>
        simp only [Choices.body, Choice.body, Choices.consuming, Choice.consuming,
          Bool.false_eq_true, ite_false] at hb
        obtain ⟨_, s₁, as₁, _, hx, hp, has⟩ := Update.bind_ok hb
        obtain ⟨-, rfl, rfl⟩ := Update.pure_ok hp
        simp only [TokenRules.transferFactory_transfer] at hx
        obtain ⟨_, _, a1, b1, h1, h2, rfl⟩ := Update.bind_ok hx
        obtain ⟨-, rfl⟩ := requireMatchExpected_ok h1
        obtain ⟨_, _, a2, b2, h3, h4, rfl⟩ := Update.bind_ok h2
        obtain ⟨-, rfl⟩ := require_ok h3
        obtain ⟨_, _, a3, b3, h5, h6, rfl⟩ := Update.bind_ok h4
        obtain ⟨-, rfl⟩ := require_ok h5
        obtain ⟨_, _, a4, b4, h7, h8, rfl⟩ := Update.bind_ok h6
        have := assertDeadlineExceeded_ok h7; subst this
        obtain ⟨_, _, a5, b5, h9, h10, rfl⟩ := Update.bind_ok h8
        have := assertWithinDeadline_ok h9; subst this
        obtain ⟨_, s₂, a6, b6, h11, h12, rfl⟩ := Update.bind_ok h10
        split at h12
        · obtain ⟨_, _, a7, b7, hcr, hp', rfl⟩ := Update.bind_ok h12
          obtain ⟨-, rfl, rfl⟩ := Update.pure_ok hp'
          obtain ⟨rfl, -⟩ := Update.create_ok hcr
          rcases State.lookup_add hl with hl' | ⟨-, h'⟩
          · exact Or.inl (consumeHoldingAmount_lookup h11 hl')
          · cases h'
        · obtain ⟨_, _, a7, b7, hcr, hp', rfl⟩ := Update.bind_ok h12
          obtain ⟨-, rfl, rfl⟩ := Update.pure_ok hp'
          obtain ⟨rfl, rfl, rfl, -⟩ := Update.create_ok hcr
          rcases State.lookup_add hl with hl' | ⟨rfl, h'⟩
          · exact Or.inl (consumeHoldingAmount_lookup h11 hl')
          · cases h'
            right
            refine ⟨?_, ?_, Or.inr ⟨cid', expectedAdmin, actors, rfl⟩⟩
            · rw [creates_exercise_iff, has]
              simp [nodesOf_append, Action.nodes, Action.nodes.nodesOf]
            · exact (single (mem_of_subset hauth (mem_of_sameParties hsame (by
                simp [Choices.controllers, Choice.controllers])))).symm
      | _ => simp [Choices.body, Choice.body] at hb

/-- **Consent to offers (Stage 1).** In any run from the empty
ledger, every active offer was created by a commit in the history that its
sender submitted and whose command named exactly its transfer. -/
theorem offer_consent {hist : List (Commit TestToken Choice × Action)} {s : State}
    (hrun : Run TestToken Choice hist s) {cid : ContractId} {o : TokenTransferOffer}
    (hl : s.lookup cid = some (.tokenTransferOffer o)) :
    ∃ c tx, (c, tx) ∈ hist ∧ Creates tx cid (.tokenTransferOffer o) ∧
      c.requester = o.transfer.sender ∧ NamesTransfer c.cmd o.transfer := by
  induction hrun generalizing cid o with
  | empty => simp [State.lookup, State.empty] at hl
  | step c _ hc ih =>
    rcases step_offer hc hl with hl' | ⟨hcr, hreq, hnames⟩
    · obtain ⟨c', tx', hmem, h⟩ := ih hl'
      exact ⟨c', tx', List.mem_append_left _ hmem, h⟩
    · exact ⟨c, _, List.mem_append_right _ (List.mem_singleton_self _), hcr, hreq, hnames⟩

end Stage1
