import SpliceLean.Stage1.TestTokenV1
import SpliceLean.LedgerLemmas

/-!
# Stage 1: balance changes, and ownership (agreed 2026-11-15)

*An owner's holdings change only with that owner's consent, given directly or
through a contract they signed* (EXPERIMENT.md). Prose and rationale:
`docs/stage1-ownership.md`.

The statement characterises, for every command, how it changes every party's
**balance** in every instrument: the total amount of the party's holdings,
locked or not (a transfer offer is a holding of its sender). The change is
given exactly, by `balanceDelta`, which is defined by cases on the command
and, for exercises, on the choice. Ownership and supply can be read off it:

* *ownership*: `balanceDelta` is non-zero for a party other than the
  requester only where that party signed the contract that moves it (once
  `Accept` is mirrored: the sender of an accepted offer);
* *supply*: summed over all parties, `balanceDelta` is non-zero only for
  creates and archives of holdings (minting and burning).

`balanceDelta` grows by one clause per mirrored choice; each clause is part of
the reviewed statement (`docs/stage1-ownership.md` lists the planned ones).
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

theorem balance_eq_sumBy (q : Party) (i : InstrumentId) (s : State) :
    balance q i s = s.sumBy (amountOf q i) := rfl

/-- One exercise, from the input contract's lookup and the body's run. -/
theorem exercise_balance {s s₂ : State} {cid : ContractId} {t : TestToken} {ch : Choice}
    {actors : List Party} {e : Env} {as : List Action}
    (hwf : s.WF) (hl : s.lookup cid = some t)
    (hb : Choice.body cid t ch e (if Choice.consuming ch then s.remove cid else s) = .ok ((), s₂, as)) :
    s₂.WF ∧ ∀ q i, balance q i s₂ = balance q i s + balanceDelta s q i (.exercise cid ch actors) := by
  cases ch with
  | TransferFactory_PublicFetch expectedAdmin actor =>
    cases t with
    | tokenRules r =>
      simp [Choice.body, Choice.consuming, TokenRules.transferFactory_publicFetch] at hb
      obtain ⟨rfl, -⟩ := hb
      exact ⟨hwf, fun q i => by simp only [balanceDelta]; grind⟩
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
      refine ⟨State.wf_add (State.wf_remove hwf cid) _, fun q i => ?_⟩
      simp only [balance_eq_sumBy, State.sumBy_add, State.sumBy_remove _ hwf hl, balanceDelta, hl]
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
      refine ⟨State.wf_add (State.wf_remove hwf cid) _, fun q i => ?_⟩
      simp only [balance_eq_sumBy, State.sumBy_add, State.sumBy_remove _ hwf hl, balanceDelta, hl]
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
      refine ⟨State.wf_add (State.wf_remove hwf cid) _, fun q i => ?_⟩
      simp only [balance_eq_sumBy, State.sumBy_add, State.sumBy_remove _ hwf hl, balanceDelta, hl]
      grind
    | _ => simp [Choice.body] at hb

  | TransferInstruction_Update extraActors =>
    cases t with
    | tokenTransferOffer o =>
      simp only [Choice.body, TokenTransferOffer.transferInstruction_update] at hb
      obtain ⟨_, _, _, _, hr, -, -⟩ := Update.bind_ok hb
      simp at hr
    | _ => simp [Choice.body] at hb

/-- One commit: it preserves well-formedness and changes every balance by
`balanceDelta`. -/
theorem applyCommit_balance {s s' : State} {c : Commit TestToken Choice} {tx : Action}
    (hwf : s.WF) (hc : applyCommit s c = .ok (s', tx)) :
    s'.WF ∧ ∀ q i, balance q i s' = balance q i s + balanceDelta s q i c.cmd := by
  obtain ⟨r, now, cmd⟩ := c
  cases cmd with
  | create t =>
    simp only [applyCommit, exec1] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    exact ⟨State.wf_add hwf t, fun q i => by
      simp only [balance_eq_sumBy, State.sumBy_add, balanceDelta]⟩
  | fetch cid actors =>
    simp only [applyCommit, exec1] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    exact ⟨hwf, fun q i => by simp only [balanceDelta]; grind⟩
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
    refine ⟨State.wf_remove hwf cid, fun q i => ?_⟩
    simp only [balance_eq_sumBy, State.sumBy_remove _ hwf hl, balanceDelta, hl]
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
    exact exercise_balance hwf hl hb

/-- Every reachable state is well formed. -/
theorem reachable_wf {s : State} (h : Reachable TestToken Choice s) : s.WF := by
  induction h with
  | empty => exact State.wf_empty
  | step c _ hc ih => exact (applyCommit_balance ih hc).1

/-- **Balance changes (Stage 1).** A valid commit on a reachable ledger changes
every party's balance of every instrument by exactly `balanceDelta`.
Agreed 2026-11-15 (docs/stage1-ownership.md). -/
theorem balance_change (q : Party) (i : InstrumentId) {s s' : State}
    {c : Commit TestToken Choice} {tx : Action}
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    balance q i s' = balance q i s + balanceDelta s q i c.cmd :=
  (applyCommit_balance (reachable_wf hs) hc).2 q i

end Stage1
