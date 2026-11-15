import SpliceLean.Stage1.Supply

/-!
# Stage 1: consent to offers (agreed 2026-11-15)

`ownership` says that in a commit by someone else, `p`'s balance falls only
when the requester accepts an offer from `p`. It does not say that `p` ever
agreed to that offer: in an arbitrary state an offer from `p` could simply be
there. This property closes the gap, over the history of the ledger.

**The property: `offer_consent`.** Every active `TokenTransferOffer` was
created by a commit that its sender submitted, and that commit named exactly
the offer's transfer: either it created the offer directly, which only the
instrument admin can do for its own offer, or it instructed that transfer
through the factory (`TransferFactory_Transfer`, expecting the instrument
admin), which checked the deadlines at that time.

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

/-- The command names the transfer `transfer`: it is a direct create of the
offer for it, which only the instrument admin can submit, as the offer's
sender; or the factory choice instructing it, on some `TokenRules` contract,
expecting the transfer's instrument admin.
Model: the two ways a commit can ask for an offer -/
def NamesTransfer (cmd : Cmd) (transfer : Transfer) : Prop :=
  (cmd = .create (.tokenTransferOffer { transfer }) ∧
    transfer.sender = transfer.instrumentId.admin) ∨
  ∃ rulesCid,
    cmd = .exercise rulesCid (.TransferFactory_Transfer transfer.instrumentId.admin transfer)

/-! ### Proof -/

theorem creates_exercise_iff {cid₀ cid : ContractId} {t₀ t : TestToken} {ch : ChoiceRef Choice}
    {actors : List Party} {consuming : Bool} {as : List Action} :
    Creates (.exercise cid₀ t₀ ch actors consuming as) cid t ↔
      Action.create cid t ∈ Action.nodes.nodesOf as := by
  simp [Creates, Action.nodes]

/-- One commit: an offer active after it was active before, or was created by
it, with the requester as its sender and a command naming its transfer. -/
theorem step_offer {s s' : State} {c : Commit TestToken Choice} {tx : Action}
    (hwf : s.WF) (hc : applyCommit s c = .ok (s', tx)) {cid : ContractId} {o : TokenTransferOffer}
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
      have hs : o.transfer.sender = r := single (mem_of_subset hauth (by
        simp [Template.signatories, TestToken.signatories]))
      have ha : o.transfer.instrumentId.admin = r := single (mem_of_subset hauth (by
        simp [Template.signatories, TestToken.signatories]))
      exact ⟨by simp [Creates, Action.nodes], hs.symm, Or.inl ⟨rfl, hs.trans ha.symm⟩⟩
  | archive cid' =>
    obtain rfl := exec1_archive_run hc
    exact Or.inl (State.lookup_remove hl)
  | exercise cid' ch =>
    obtain ⟨t', hl₁, hauth⟩ := exec1_exercise_ok hc
    obtain ⟨t, as, hl₀, hb, rfl⟩ := exec1_exercise_run hc
    obtain rfl : t = t' := Option.some.inj (hl₀.symm.trans hl₁)
    rcases (body_spec hwf hl₀ hb).2.2 cid o hl with h | ⟨hcr, rfl⟩
    · exact Or.inl h
    · right
      refine ⟨(creates_exercise_iff).2 hcr, ?_, Or.inr ⟨cid', rfl⟩⟩
      cases t with
      | tokenRules _ =>
        exact (single (mem_of_subset hauth (by
          simp [Choices.controllers, Choice.controllers]))).symm
      | _ => simp [Choices.body, Choice.body] at hb

/-- Every state of a run is well formed. -/
theorem run_wf {hist : List (Commit TestToken Choice × Action)} {s : State}
    (h : Run TestToken Choice hist s) : s.WF := by
  induction h with
  | empty => exact State.wf_empty
  | step c _ hc ih => exact (applyCommit_weight (fun _ _ => false) ih hc).1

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
  | step c hprev hc ih =>
    rcases step_offer (run_wf hprev) hc hl with hl' | ⟨hcr, hreq, hnames⟩
    · obtain ⟨c', tx', hmem, h⟩ := ih hl'
      exact ⟨c', tx', List.mem_append_left _ hmem, h⟩
    · exact ⟨c, _, List.mem_append_right _ (List.mem_singleton_self _), hcr, hreq, hnames⟩

end Stage1
