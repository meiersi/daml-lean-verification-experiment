import SpliceLean.Stage1.TestTokenV1
import SpliceLean.LedgerLemmas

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
That is where the code is analysed, body by body. `ownership` then follows
from it and the authorization checks. The same lemma gives supply: summed
over all parties, every exercise changes nothing.
-/

namespace Stage1

open Daml Ledger

/-- `view` of the `Holding` interface, closed over its two implementations;
`none` for a contract that is not a holding.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L32-L33 -/
def holdingView? : TestToken → Option HoldingView
  | .token t => some t.holding                                       -- T:33
  | .tokenTransferOffer o => some (transferHoldingView o.transfer)  -- T:48-49
  | .tokenRules _ => none

/-- The amount of instrument `i` that contract `t` holds for `q`: its
holding view's amount if it is a holding owned by `q` for `i`, else zero.
Model: a contract's contribution to a balance -/
def amountOf (q : Party) (i : InstrumentId) (t : TestToken) : Decimal :=
  match holdingView? t with
  | some h => if h.owner = q ∧ h.instrumentId = i then h.amount else 0
  | none => 0

/-- `q`'s balance of instrument `i` in the ACS: the total amount of `q`'s
holdings for `i`, locked or not.
Model: balance, as wallets compute it over the `Holding` interface -/
def balance (q : Party) (i : InstrumentId) (s : State) : Decimal :=
  (s.active.map fun (_, t) => amountOf q i t).sum

/-- How a successful command changes `q`'s balance of `i`, from the ACS `s` it
runs in: by cases on the command and the choice.

* create: plus the created holding's amount;
* archive: minus the archived holding's amount;
* fetch: nothing;
* exercise: per choice, one clause each, as agreed
  (docs/stage1-ownership.md): what the choice creates minus what it consumes.

Model: the reviewed balance-change characterisation (docs/stage1-ownership.md) -/
def balanceDelta (s : State) (q : Party) (i : InstrumentId) : Cmd → Decimal
  | .create t => amountOf q i t
  | .archive cid _ =>
    match s.lookup cid with
    | some t => -amountOf q i t
    | none => 0
  | .fetch .. => 0
  | .exercise _ (.TransferFactory_PublicFetch ..) _ => 0
  | .exercise cid .TransferInstruction_Withdraw _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      amountOf q i (.token { holding := { transferHoldingView o.transfer with lock := none } })
        - amountOf q i (.tokenTransferOffer o)
    | _ => 0
  | .exercise cid .TransferInstruction_Reject _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      amountOf q i (.token { holding := { transferHoldingView o.transfer with lock := none } })
        - amountOf q i (.tokenTransferOffer o)
    | _ => 0
  | .exercise cid .TransferInstruction_Accept _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      amountOf q i (.token { holding := { transferHoldingView o.transfer with
          owner := o.transfer.receiver, lock := none } })
        - amountOf q i (.tokenTransferOffer o)
    | _ => 0
  | .exercise _ (.TransferInstruction_Update ..) _ => 0
  | .exercise _ (.TransferFactory_Transfer ..) _ => 0

/-! ### Weights: balances and supply as instances of one sum -/

/-- The amount a contract holds, counted when its holding view's owner and
instrument satisfy `P`; zero otherwise, and for non-holdings. A balance counts
one owner and one instrument; supply counts one instrument and every owner.
Model: generalisation of `amountOf`, for proofs shared by balance and supply -/
def weightOf (P : Party → InstrumentId → Bool) (t : TestToken) : Decimal :=
  match holdingView? t with
  | some h => if P h.owner h.instrumentId then h.amount else 0
  | none => 0

/-- `balanceDelta`, for any weight: what each command creates minus what it
consumes, counted by `weightOf P`.
Model: generalisation of `balanceDelta`, for proofs shared by balance and supply -/
def weightDelta (P : Party → InstrumentId → Bool) (s : State) : Cmd → Decimal
  | .create t => weightOf P t
  | .archive cid _ =>
    match s.lookup cid with
    | some t => -weightOf P t
    | none => 0
  | .fetch .. => 0
  | .exercise _ (.TransferFactory_PublicFetch ..) _ => 0
  | .exercise cid .TransferInstruction_Withdraw _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      weightOf P (.token { holding := { transferHoldingView o.transfer with lock := none } })
        - weightOf P (.tokenTransferOffer o)
    | _ => 0
  | .exercise cid .TransferInstruction_Reject _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      weightOf P (.token { holding := { transferHoldingView o.transfer with lock := none } })
        - weightOf P (.tokenTransferOffer o)
    | _ => 0
  | .exercise cid .TransferInstruction_Accept _ =>
    match s.lookup cid with
    | some (.tokenTransferOffer o) =>
      weightOf P (.token { holding := { transferHoldingView o.transfer with
          owner := o.transfer.receiver, lock := none } })
        - weightOf P (.tokenTransferOffer o)
    | _ => 0
  | .exercise _ (.TransferInstruction_Update ..) _ => 0
  | .exercise _ (.TransferFactory_Transfer ..) _ => 0

/-- The predicate of a balance: owner `q`, instrument `i`.
Model: instance of `weightOf` -/
def ownedBy (q : Party) (i : InstrumentId) : Party → InstrumentId → Bool :=
  fun o j => decide (o = q ∧ j = i)

theorem amountOf_eq_weightOf (q : Party) (i : InstrumentId) :
    amountOf q i = weightOf (ownedBy q i) := by
  funext t; simp only [amountOf, weightOf, ownedBy, decide_eq_true_eq]

theorem balance_eq_weight (q : Party) (i : InstrumentId) (s : State) :
    balance q i s = s.sumBy (weightOf (ownedBy q i)) := by
  rw [← amountOf_eq_weightOf]; rfl

theorem balanceDelta_eq_weightDelta (q : Party) (i : InstrumentId) (s : State) (cmd : Cmd) :
    balanceDelta s q i cmd = weightDelta (ownedBy q i) s cmd := by
  cases cmd with
  | exercise cid ch actors =>
    cases ch <;> simp only [balanceDelta, weightDelta, amountOf_eq_weightOf]
  | _ => simp only [balanceDelta, weightDelta, amountOf_eq_weightOf]

theorem weightOf_of_view {t : TestToken} {v : HoldingView} (h : holdingView? t = some v)
    (P : Party → InstrumentId → Bool) :
    weightOf P t = if P v.owner v.instrumentId then v.amount else 0 := by
  simp [weightOf, h]


/-! ### The helpers of `TransferFactory_Transfer` -/

/-- The contract id behind a `HoldingCid`.
Model: projection of the closed `ContractId Holding` -/
def HoldingCid.contractId : HoldingCid → ContractId
  | .TokenCid cid => cid
  | .TokenTransferOfferCid cid => cid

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

/-- The input loop archives holdings of the sender for the instrument, and
lowers any weight by their total, if it counts the sender and instrument. -/
theorem consumeInputs_ok {sender : Party} {instr : InstrumentId} :
    ∀ {l : List HoldingCid} {s s' : State} {amts : List Decimal} {as : List Action},
      s.WF → consumeInputs sender instr l e s = .ok (amts, s', as) →
      s'.WF ∧ s'.sumBy (weightOf P) =
        s.sumBy (weightOf P) - (if P sender instr then amts.sum else 0)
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
    obtain ⟨-, rfl⟩ := requireMatchExpected_ok hk
    obtain ⟨_, s₅, _, _, ha, h5, -⟩ := Update.bind_ok h4
    obtain ⟨t', hl', rfl⟩ := archiveHolding_ok ha
    rw [hl] at hl'
    cases hl'
    obtain ⟨rest, s₆, _, _, hrec, hp, -⟩ := Update.bind_ok h5
    obtain ⟨rfl, rfl, -⟩ := Update.pure_ok hp
    have hwf₁ := State.wf_remove hwf hc.contractId
    obtain ⟨hwf₂, hbal⟩ := consumeInputs_ok hwf₁ hrec
    refine ⟨hwf₂, ?_⟩
    rw [hbal, State.sumBy_remove _ hwf hl, weightOf_of_view hv, hown, hins]
    simp only [List.sum_cons]
    split <;> grind

/-- `consumeHoldingAmount` lowers any weight that counts the sender and
instrument by exactly the transfer amount: the inputs go, the change comes
back. -/
theorem consumeHoldingAmount_ok {sender : Party} {l : List HoldingCid} {amount : Decimal}
    {instr : InstrumentId} {r : Option ContractId} (hwf : s.WF)
    (h : consumeHoldingAmount sender l amount instr e s = .ok (r, s', as)) :
    s'.WF ∧ s'.sumBy (weightOf P) =
      s.sumBy (weightOf P) - (if P sender instr then amount else 0) := by
  simp only [consumeHoldingAmount] at h
  obtain ⟨amts, s₁, _, _, hc, h1, -⟩ := Update.bind_ok h
  obtain ⟨hwf₁, hbal₁⟩ := consumeInputs_ok hwf hc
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
    rw [State.sumBy_add, hbal₁]
    simp only [weightOf, holdingView?]
    repeat' split
    all_goals grind

end

/-- One exercise, from the input contract's lookup and the body's run. -/
theorem exercise_weight (P : Party → InstrumentId → Bool) {s s₂ : State} {cid : ContractId}
    {t : TestToken} {ch : Choice} {actors : List Party} {e : Env} {as : List Action}
    (hwf : s.WF) (hl : s.lookup cid = some t)
    (hb : Choice.body cid t ch e (if Choice.consuming ch then s.remove cid else s) = .ok ((), s₂, as)) :
    s₂.WF ∧ s₂.sumBy (weightOf P) = s.sumBy (weightOf P) + weightDelta P s (.exercise cid ch actors) := by
  cases ch with
  | TransferFactory_PublicFetch expectedAdmin actor =>
    cases t with
    | tokenRules r =>
      simp [Choice.body, Choice.consuming, TokenRules.transferFactory_publicFetch] at hb
      obtain ⟨rfl, -⟩ := hb
      exact ⟨hwf, by simp only [weightDelta]; grind⟩
    | _ => simp [Choice.body] at hb
  | TransferInstruction_Withdraw =>
    cases t with
    | tokenTransferOffer o =>
      simp only [Choice.body, Choice.consuming, TokenTransferOffer.transferInstruction_withdraw,
        ite_true] at hb
      obtain ⟨r, s₁, _, _, hr, hp, -⟩ := Update.bind_ok hb
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
      obtain ⟨_, s₁', _, _, hc, hp', -⟩ := Update.bind_ok hr
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
      obtain ⟨rfl, -⟩ := Update.create_ok hc
      refine ⟨State.wf_add (State.wf_remove hwf cid) _, ?_⟩
      simp only [State.sumBy_add, State.sumBy_remove _ hwf hl, weightDelta, hl]
      grind
    | _ => simp [Choice.body] at hb

  | TransferInstruction_Reject =>
    cases t with
    | tokenTransferOffer o =>
      simp only [Choice.body, Choice.consuming, TokenTransferOffer.transferInstruction_reject,
        ite_true] at hb
      obtain ⟨r, s₁, _, _, hr, hp, -⟩ := Update.bind_ok hb
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
      obtain ⟨_, s₁', _, _, hc, hp', -⟩ := Update.bind_ok hr
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
      obtain ⟨rfl, -⟩ := Update.create_ok hc
      refine ⟨State.wf_add (State.wf_remove hwf cid) _, ?_⟩
      simp only [State.sumBy_add, State.sumBy_remove _ hwf hl, weightDelta, hl]
      grind
    | _ => simp [Choice.body] at hb

  | TransferInstruction_Accept =>
    cases t with
    | tokenTransferOffer o =>
      simp only [Choice.body, Choice.consuming, TokenTransferOffer.transferInstruction_accept,
        ite_true] at hb
      obtain ⟨r, s₁, _, _, hr, hp, -⟩ := Update.bind_ok hb
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
      obtain ⟨_, s₁', _, _, hc, hp', -⟩ := Update.bind_ok hr
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
      obtain ⟨rfl, -⟩ := Update.create_ok hc
      refine ⟨State.wf_add (State.wf_remove hwf cid) _, ?_⟩
      simp only [State.sumBy_add, State.sumBy_remove _ hwf hl, weightDelta, hl]
      grind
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
      obtain ⟨_, s₁, _, _, hx, hp, -⟩ := Update.bind_ok hb
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
      simp only [TokenRules.transferFactory_transfer] at hx
      obtain ⟨_, _, _, _, h1, h2, -⟩ := Update.bind_ok hx
      obtain ⟨-, rfl⟩ := requireMatchExpected_ok h1
      obtain ⟨_, _, _, _, h3, h4, -⟩ := Update.bind_ok h2
      obtain ⟨-, rfl⟩ := require_ok h3
      obtain ⟨_, _, _, _, h5, h6, -⟩ := Update.bind_ok h4
      obtain ⟨-, rfl⟩ := require_ok h5
      obtain ⟨_, _, _, _, h7, h8, -⟩ := Update.bind_ok h6
      have := assertDeadlineExceeded_ok h7; subst this
      obtain ⟨_, _, _, _, h9, h10, -⟩ := Update.bind_ok h8
      have := assertWithinDeadline_ok h9; subst this
      obtain ⟨_, s₂, _, _, h11, h12, -⟩ := Update.bind_ok h10
      obtain ⟨hwf₂, hbal₂⟩ := consumeHoldingAmount_ok hwf h11
      split at h12
      · obtain ⟨_, _, _, _, hcr, hp', -⟩ := Update.bind_ok h12
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
        obtain ⟨rfl, -⟩ := Update.create_ok hcr
        refine ⟨State.wf_add hwf₂ _, ?_⟩
        rw [State.sumBy_add, hbal₂]
        simp only [weightDelta, weightOf, holdingView?, transferHoldingView]
        split <;> grind
      · obtain ⟨_, _, _, _, hcr, hp', -⟩ := Update.bind_ok h12
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
        obtain ⟨rfl, -⟩ := Update.create_ok hcr
        refine ⟨State.wf_add hwf₂ _, ?_⟩
        rw [State.sumBy_add, hbal₂]
        simp only [weightDelta, weightOf, holdingView?, transferHoldingView]
        split <;> grind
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
  | fetch cid actors =>
    simp only [applyCommit, exec1] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    exact ⟨hwf, by simp only [weightDelta]; grind⟩
  | archive cid actors =>
    simp only [applyCommit, exec1] at hc
    split at hc
    · cases hc
    rename_i t hl
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    refine ⟨State.wf_remove hwf cid, ?_⟩
    simp only [State.sumBy_remove _ hwf hl, weightDelta, hl]
    grind
  | exercise cid ch actors =>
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
    exact exercise_weight P hwf hl hb

/-- Every reachable state is well formed. -/
theorem reachable_wf {s : State} (h : Reachable TestToken Choice s) : s.WF := by
  induction h with
  | empty => exact State.wf_empty
  | step c _ hc ih => exact (applyCommit_weight (fun _ _ => false) ih hc).1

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