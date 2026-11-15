import SpliceLean.Stage1.Ownership

/-!
# Stage 1: transfers refine an escrow spec (proved; statement awaiting review)

A high-level characterisation of "transfers work as expected": the token
code, seen through an abstraction function, behaves like a small escrow
system that can be read without the Daml. Prose and rationale:
`docs/stage1-escrow.md`.

**The abstract system** (`Escrow.State`, `Escrow.Step`). Each party has a
*free* balance per instrument, and there is a set of *pending* transfers,
keyed by id. A step is taken by one party:

* `instruct`: the sender moves `amount` from its free balance into a new
  pending transfer to someone else;
* `accept`: the receiver takes a pending transfer; it is credited to the
  receiver's free balance;
* `reject` (the receiver) and `withdraw` (the sender): the pending transfer
  goes back to the sender's free balance;
* `mint` and `burn`: the instrument admin creates or destroys free amounts of
  its own; `mintOffer` and `burnOffer`: the same, directly as a pending
  transfer from the admin;
* `stutter`: nothing changes.

Pending ids are fresh: a new pending transfer gets an id that was never
used, so a settled transfer can never come back.

**The property: `refines`.** Every commit on a reachable ledger is one step
of the escrow system, taken by the commit's requester, between the
abstractions of the states before and after.
-/

namespace Stage1

open Daml Ledger

namespace Escrow

/-- The abstract state: free balances, pending transfers by id, and the next
fresh id.
Model: the escrow spec of transfers (docs/stage1-escrow.md) -/
structure State where
  free : Party → InstrumentId → Decimal
  pending : ContractId → Option Transfer
  nextId : ContractId

/-- The initial state: no balances, nothing pending.
Model: the escrow spec of transfers -/
def State.init : State := ⟨fun _ _ => 0, fun _ => none, 0⟩

/-- Add `a` to `p`'s free balance of `i`.
Model: the escrow spec of transfers -/
def credit (f : Party → InstrumentId → Decimal) (p : Party) (i : InstrumentId) (a : Decimal) :
    Party → InstrumentId → Decimal :=
  fun q j => if q = p ∧ j = i then f q j + a else f q j

/-- Make `t` pending under `cid`.
Model: the escrow spec of transfers -/
def put (m : ContractId → Option Transfer) (cid : ContractId) (t : Transfer) :
    ContractId → Option Transfer :=
  fun c => if c = cid then some t else m c

/-- Settle the pending transfer `cid`.
Model: the escrow spec of transfers -/
def drop (m : ContractId → Option Transfer) (cid : ContractId) : ContractId → Option Transfer :=
  fun c => if c = cid then none else m c

/-- One step of the escrow system, taken by the given party. Every step may
advance the fresh-id counter (to `n`); a new pending transfer gets an id in
`[A.nextId, n)`.
Model: the escrow spec of transfers (docs/stage1-escrow.md) -/
inductive Step : State → Party → State → Prop
  /-- Nothing changes (e.g. a fetch, or a transfer to oneself). -/
  | stutter (A : State) (p : Party) (n : ContractId) (hn : A.nextId ≤ n) :
      Step A p { A with nextId := n }
  /-- The sender puts `t.amount` of its free balance into a new pending transfer. -/
  | instruct (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hfresh : A.nextId ≤ cid) (hn : cid < n)
      (hother : t.sender ≠ t.receiver) (hpos : 0 < t.amount)
      (hfunds : t.amount ≤ A.free t.sender t.instrumentId) :
      Step A t.sender
        { free := credit A.free t.sender t.instrumentId (-t.amount)
          pending := put A.pending cid t
          nextId := n }
  /-- The receiver accepts: the amount becomes the receiver's. -/
  | accept (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hp : A.pending cid = some t) (hn : A.nextId ≤ n) :
      Step A t.receiver
        { free := credit A.free t.receiver t.instrumentId t.amount
          pending := drop A.pending cid
          nextId := n }
  /-- The receiver rejects: the amount goes back to the sender. -/
  | reject (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hp : A.pending cid = some t) (hn : A.nextId ≤ n) :
      Step A t.receiver
        { free := credit A.free t.sender t.instrumentId t.amount
          pending := drop A.pending cid
          nextId := n }
  /-- The sender withdraws: the amount goes back to the sender. -/
  | withdraw (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hp : A.pending cid = some t) (hn : A.nextId ≤ n) :
      Step A t.sender
        { free := credit A.free t.sender t.instrumentId t.amount
          pending := drop A.pending cid
          nextId := n }
  /-- The admin creates a free amount of its own instrument, for itself. -/
  | mint (A : State) (i : InstrumentId) (a : Decimal) (n : ContractId)
      (hpos : 0 < a) (hn : A.nextId ≤ n) :
      Step A i.admin { A with free := credit A.free i.admin i a, nextId := n }
  /-- The admin destroys a free amount of its own. -/
  | burn (A : State) (i : InstrumentId) (a : Decimal) (n : ContractId)
      (hpos : 0 < a) (hfunds : a ≤ A.free i.admin i) (hn : A.nextId ≤ n) :
      Step A i.admin { A with free := credit A.free i.admin i (-a), nextId := n }
  /-- The admin creates a pending transfer from itself, from new amounts. -/
  | mintOffer (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hadmin : t.sender = t.instrumentId.admin)
      (hfresh : A.nextId ≤ cid) (hn : cid < n) (hpos : 0 < t.amount) :
      Step A t.sender { A with pending := put A.pending cid t, nextId := n }
  /-- The admin destroys a pending transfer from itself. -/
  | burnOffer (A : State) (cid : ContractId) (t : Transfer) (n : ContractId)
      (hadmin : t.sender = t.instrumentId.admin)
      (hp : A.pending cid = some t) (hn : A.nextId ≤ n) :
      Step A t.sender { A with pending := drop A.pending cid, nextId := n }

end Escrow

/-- The free amount of `i` that contract `t` holds for `p`: a `Token`'s amount
if `p` owns it and it is of `i`. (Every `Token` is unlocked, by `ensure`.)
Model: the abstraction function of the escrow spec -/
def freeOf (p : Party) (i : InstrumentId) : TestToken → Decimal
  | .token tok => if tok.holding.owner = p ∧ tok.holding.instrumentId = i then tok.holding.amount else 0
  | _ => 0

/-- The transfer a contract stands for in the escrow state: an offer's
transfer; nothing for other contracts.
Model: the abstraction function of the escrow spec -/
def transferOf? : TestToken → Option Transfer
  | .tokenTransferOffer o => some o.transfer
  | _ => none

/-- The escrow state a ledger state stands for: free balances are the
`Token`s, pending transfers are the `TokenTransferOffer`s by contract id, and
the fresh-id counter is the ledger's.
Model: the abstraction function of the escrow spec (docs/stage1-escrow.md) -/
def abstraction (s : State) : Escrow.State where
  free p i := s.sumBy (freeOf p i)
  pending cid := (s.lookup cid).bind transferOf?
  nextId := s.nextId

theorem abstraction_empty : abstraction State.empty = Escrow.State.init := by
  simp [abstraction, Escrow.State.init, Ledger.State.empty, Ledger.State.lookup,
    Ledger.State.sumBy]

/-! ### Proof -/

namespace Escrow

theorem State.ext {A B : State} (h1 : A.free = B.free) (h2 : A.pending = B.pending)
    (h3 : A.nextId = B.nextId) : A = B := by
  cases A; cases B; simp_all

theorem credit_eq (f : Party → InstrumentId → Decimal) (p : Party) (i : InstrumentId)
    (a : Decimal) (q : Party) (j : InstrumentId) :
    credit f p i a q j = f q j + (if p = q ∧ i = j then a else 0) := by
  unfold credit
  by_cases h1 : q = p <;> by_cases h2 : j = i <;> simp_all <;> grind

theorem stutter' (A : State) (p : Party) : Step A p A := by
  have := Step.stutter A p A.nextId (Nat.le_refl _)
  cases A; exact this

end Escrow

section Abstraction
variable {s : State}

theorem free_add (t : TestToken) (p : Party) (i : InstrumentId) :
    (abstraction (s.add t).2).free p i = (abstraction s).free p i + freeOf p i t :=
  State.sumBy_add _ _ _

theorem free_remove (hwf : s.WF) {cid : ContractId} {t : TestToken} (hl : s.lookup cid = some t)
    (p : Party) (i : InstrumentId) :
    (abstraction (s.remove cid)).free p i = (abstraction s).free p i - freeOf p i t :=
  State.sumBy_remove _ hwf hl

theorem pending_add (hwf : s.WF) (t : TestToken) (cid : ContractId) :
    (abstraction (s.add t).2).pending cid =
      if cid = s.nextId then transferOf? t else (abstraction s).pending cid := by
  simp only [abstraction, State.lookup_add_eq hwf]
  split <;> rfl

theorem pending_remove (cid₀ cid : ContractId) :
    (abstraction (s.remove cid₀)).pending cid =
      if cid = cid₀ then none else (abstraction s).pending cid := by
  simp only [abstraction, State.lookup_remove_eq]
  split <;> rfl

theorem pending_fresh (hwf : s.WF) : (abstraction s).pending s.nextId = none := by
  simp [abstraction, State.lookup_none_of_wf hwf (Nat.le_refl _)]

/-- Free balances count unlocked holdings by their view. -/
theorem countsUnlocked_freeOf (p : Party) (i : InstrumentId) :
    CountsUnlocked (freeOf p i) (fun q j => decide (q = p ∧ j = i)) := by
  intro t v hv hlock
  cases t with
  | token tok =>
    simp only [holdingView?, Option.some.injEq] at hv; subst hv
    simp [freeOf]
  | tokenTransferOffer o =>
    simp only [holdingView?, Option.some.injEq] at hv; subst hv
    simp [transferHoldingView] at hlock
  | tokenRules _ => simp [holdingView?] at hv

theorem sum_nonneg_map (f : TestToken → Decimal) :
    ∀ {l : List (ContractId × TestToken)}, (∀ e ∈ l, 0 ≤ f e.2) → 0 ≤ (l.map fun e => f e.2).sum
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (List.mem_cons_self ..)
    have h2 := sum_nonneg_map f (l := l) (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- On a well-formed ACS whose contracts satisfy `ensure`, free balances are
not negative. -/
theorem free_nonneg (hwf : s.WF)
    (hens : ∀ c t, s.lookup c = some t → Template.ensure t = true) (p : Party) (i : InstrumentId) :
    0 ≤ (abstraction s).free p i := by
  apply sum_nonneg_map
  intro e he
  have h := hens _ _ (State.lookup_of_mem hwf he)
  cases e with
  | mk c t =>
    cases t with
    | token tok =>
      simp only [Template.ensure, TestToken.ensure, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [freeOf]; split <;> grind
    | _ => simp [freeOf]

end Abstraction


section Frame
variable {e : Env} {s s' : State} {as : List Action}

/-- The input loop keeps the id counter and every offer: it archives only
unlocked holdings, which offers are not. -/
theorem consumeInputs_frame {sender : Party} {instr : InstrumentId} :
    ∀ {l : List HoldingCid} {s s' : State} {amts : List Decimal} {as : List Action},
      consumeInputs sender instr l e s = .ok (amts, s', as) →
      s'.nextId = s.nextId ∧
      ∀ c o, s.lookup c = some (.tokenTransferOffer o) → s'.lookup c = some (.tokenTransferOffer o)
  | [], s, s', amts, as, h => by
    simp only [consumeInputs] at h
    obtain ⟨-, rfl, -⟩ := Update.pure_ok h
    exact ⟨rfl, fun _ _ => id⟩
  | hc :: l, s, s', amts, as, h => by
    simp only [consumeInputs] at h
    obtain ⟨v, s₁, _, _, hf, h1, -⟩ := Update.bind_ok h
    obtain ⟨rfl, t, hl, hv⟩ := fetchHoldingView_ok hf
    obtain ⟨_, s₂, _, _, ho, h2, -⟩ := Update.bind_ok h1
    obtain ⟨-, rfl⟩ := requireMatchExpected_ok ho
    obtain ⟨_, s₃, _, _, hi, h3, -⟩ := Update.bind_ok h2
    obtain ⟨-, rfl⟩ := requireMatchExpected_ok hi
    obtain ⟨_, s₄, _, _, hk, h4, -⟩ := Update.bind_ok h3
    obtain ⟨hlock, rfl⟩ := requireMatchExpected_ok hk
    obtain ⟨_, s₅, _, _, ha, h5, -⟩ := Update.bind_ok h4
    obtain ⟨_, -, rfl⟩ := archiveHolding_ok ha
    obtain ⟨_, s₆, _, _, hrec, hp, -⟩ := Update.bind_ok h5
    obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
    obtain ⟨hn, hoff⟩ := consumeInputs_frame hrec
    refine ⟨hn, fun c o hc' => hoff c o ?_⟩
    rw [State.lookup_remove_eq]
    split
    · rename_i heq
      subst heq
      rw [hl] at hc'
      cases hc'
      simp [holdingView?, transferHoldingView] at hv
      subst hv
      simp at hlock
    · exact hc'

/-- `consumeHoldingAmount`: the id counter does not go down, the offers are
exactly those before, and every new contract satisfies `ensure`. -/
theorem consumeHoldingAmount_frame {sender : Party} {l : List HoldingCid} {amount : Decimal}
    {instr : InstrumentId} {r : Option ContractId}
    (h : consumeHoldingAmount sender l amount instr e s = .ok (r, s', as)) :
    s.nextId ≤ s'.nextId ∧
    (∀ c o, s'.lookup c = some (.tokenTransferOffer o) ↔ s.lookup c = some (.tokenTransferOffer o)) ∧
    (∀ c t, s'.lookup c = some t → s.lookup c = some t ∨ Template.ensure t = true) := by
  have hback := fun {c o} => consumeHoldingAmount_lookup h (cid := c) (o := o)
  simp only [consumeHoldingAmount] at h
  obtain ⟨amts, s₁, _, _, hc, h1, -⟩ := Update.bind_ok h
  obtain ⟨hn, hoff⟩ := consumeInputs_frame hc
  have hlk := consumeInputs_lookup hc
  split at h1
  · simp at h1
  split at h1
  · obtain ⟨-, rfl, -⟩ := Update.pure_ok h1
    exact ⟨hn ▸ Nat.le_refl _, fun c o => ⟨hback, hoff c o⟩,
      fun c t hl => Or.inl (hlk c t hl)⟩
  · obtain ⟨_, s₂, _, _, hcr, hp, -⟩ := Update.bind_ok h1
    obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
    obtain ⟨rfl, -, -, hens, -⟩ := Update.create_ok hcr
    refine ⟨by simp [State.add, hn], fun c o => ⟨hback, fun h0 => ?_⟩, fun c t hl => ?_⟩
    · exact State.lookup_append_of_some _ (hoff c o h0)
    · rcases State.lookup_add hl with hl' | ⟨-, rfl⟩
      · exact Or.inl (hlk c t hl')
      · exact Or.inr hens

end Frame


section Steps
variable {s : State}

/-- The offers determine the pending transfers. -/
theorem pending_eq_of_offers {s' : State}
    (h : ∀ c o, s'.lookup c = some (.tokenTransferOffer o) ↔ s.lookup c = some (.tokenTransferOffer o)) :
    (abstraction s').pending = (abstraction s).pending := by
  funext c
  simp only [abstraction]
  cases h1 : s.lookup c with
  | some t =>
    cases t with
    | tokenTransferOffer o => rw [(h c o).2 h1]
    | _ =>
      cases h2 : s'.lookup c with
      | none => rfl
      | some t' =>
        cases t' with
        | tokenTransferOffer o' => have := (h c o').1 h2; rw [h1] at this; cases this
        | _ => rfl
  | none =>
    cases h2 : s'.lookup c with
    | none => rfl
    | some t' =>
      cases t' with
      | tokenTransferOffer o' => have := (h c o').1 h2; rw [h1] at this; cases this
      | _ => rfl

/-- Settling the offer `cid` into an unlocked token for `w`: `w` is credited
the amount, and the transfer is no longer pending. -/
theorem abstraction_settle (hwf : s.WF) {cid : ContractId} {o : TokenTransferOffer}
    (hl : s.lookup cid = some (.tokenTransferOffer o)) (w : Party) :
    abstraction ((s.remove cid).add
        (.token ⟨⟨w, o.transfer.instrumentId, o.transfer.amount, none⟩⟩)).2 =
      { free := Escrow.credit (abstraction s).free w o.transfer.instrumentId o.transfer.amount
        pending := Escrow.drop (abstraction s).pending cid
        nextId := s.nextId + 1 } := by
  have hwf₁ := State.wf_remove hwf cid
  apply Escrow.State.ext
  · funext q j; dsimp only
    rw [free_add, free_remove hwf hl, Escrow.credit_eq]
    simp [freeOf]; grind
  · funext c
    rw [pending_add hwf₁, pending_remove]
    simp only [Escrow.drop]
    split
    · rename_i hc
      have : c ≠ cid := by
        intro h; subst h
        have h1 : c < s.nextId := by simpa using hwf.2 _ (State.mem_of_lookup hl)
        have h2 : c = s.nextId := by simpa [State.remove] using hc
        exact Nat.ne_of_lt h1 h2
      simp only [this, ite_false, transferOf?]
      rw [show c = s.nextId from hc]
      exact (pending_fresh hwf).symm
    · rfl
  · rfl

/-- The ensure invariant through settling an offer into a token. -/
theorem ens_settle (hens : ∀ c t, s.lookup c = some t → Template.ensure t = true)
    {cid : ContractId} {tok : TestToken} (htok : Template.ensure tok = true) :
    ∀ c t, ((s.remove cid).add tok).2.lookup c = some t → Template.ensure t = true := by
  intro c t hl
  rcases State.lookup_add hl with hl' | ⟨-, rfl⟩
  · exact hens _ _ (State.lookup_remove hl')
  · exact htok

end Steps

/-- **One commit, with the `ensure` invariant.** On a well-formed ACS whose
contracts satisfy `ensure`, a commit keeps the invariant, and is one escrow
step taken by its requester. -/
theorem step_escrow {s s' : State} {c : Commit TestToken Choice} {tx : Action} (hwf : s.WF)
    (hens : ∀ c t, s.lookup c = some t → Template.ensure t = true)
    (hc : applyCommit s c = .ok (s', tx)) :
    (∀ c t, s'.lookup c = some t → Template.ensure t = true) ∧
      Escrow.Step (abstraction s) c.requester (abstraction s') := by
  have hwf' := (applyCommit_weight (fun _ _ => false) hwf hc).1
  obtain ⟨r, now, cmd⟩ := c
  simp only [applyCommit] at hc
  simp only
  cases cmd with
  | create t =>
    have hauth := exec1_create_ok hc
    have hensT := exec1_create_ensure hc
    obtain ⟨rfl, rfl⟩ := exec1_create_run hc
    have hens' : ∀ c t', (s.add t).2.lookup c = some t' → Template.ensure t' = true := by
      intro c t' hl
      rcases State.lookup_add hl with h | ⟨-, rfl⟩
      · exact hens _ _ h
      · exact hensT
    refine ⟨hens', ?_⟩
    cases t with
    | token tok =>
      have ho : tok.holding.owner = r := mem_of_subset_single hauth
        (by simp [Template.signatories, TestToken.signatories])
      have ha : tok.holding.instrumentId.admin = r := mem_of_subset_single hauth
        (by simp [Template.signatories, TestToken.signatories])
      simp only [Template.ensure, TestToken.ensure, Bool.and_eq_true, decide_eq_true_eq,
        Option.isNone_iff_eq_none] at hensT
      have hA : abstraction (s.add (.token tok)).2 =
          { free := Escrow.credit (abstraction s).free tok.holding.instrumentId.admin
              tok.holding.instrumentId tok.holding.amount
            pending := (abstraction s).pending
            nextId := s.nextId + 1 } := by
        apply Escrow.State.ext
        · funext q j; dsimp only
          rw [free_add, Escrow.credit_eq]
          simp [freeOf, ho, ← ha]
        · funext c
          rw [pending_add hwf]
          split
          · rename_i h; subst h; simp [transferOf?, pending_fresh hwf]
          · rfl
        · rfl
      rw [hA, ← ha]
      exact Escrow.Step.mint _ _ _ _ hensT.1 (Nat.le_succ _)
    | tokenTransferOffer o =>
      have hs : o.transfer.sender = r := mem_of_subset_single hauth
        (by simp [Template.signatories, TestToken.signatories])
      have ha : o.transfer.instrumentId.admin = r := mem_of_subset_single hauth
        (by simp [Template.signatories, TestToken.signatories])
      simp only [Template.ensure, TestToken.ensure, Bool.and_eq_true, decide_eq_true_eq] at hensT
      have hA : abstraction (s.add (.tokenTransferOffer o)).2 =
          { free := (abstraction s).free
            pending := Escrow.put (abstraction s).pending s.nextId o.transfer
            nextId := s.nextId + 1 } := by
        apply Escrow.State.ext
        · funext q j; dsimp only; rw [free_add]; simp [freeOf]; grind
        · funext c; rw [pending_add hwf]; simp only [Escrow.put]; split <;> rfl
        · rfl
      rw [hA, ← hs]
      exact Escrow.Step.mintOffer _ _ _ _ (hs.trans ha.symm) (Nat.le_refl _) (Nat.lt_succ_self _)
        hensT.1
    | tokenRules rules =>
      have hA : abstraction (s.add (.tokenRules rules)).2 =
          { free := (abstraction s).free, pending := (abstraction s).pending,
            nextId := s.nextId + 1 } := by
        apply Escrow.State.ext
        · funext q j; dsimp only; rw [free_add]; simp [freeOf]; grind
        · funext c
          rw [pending_add hwf]
          split
          · rename_i h; subst h; simp [transferOf?, pending_fresh hwf]
          · rfl
        · rfl
      rw [hA]
      exact Escrow.Step.stutter _ _ _ (Nat.le_succ _)
  | archive cid =>
    obtain ⟨t, hl, hauth⟩ := exec1_archive_ok hc
    obtain rfl := exec1_archive_run hc
    refine ⟨fun c t' h => hens _ _ (State.lookup_remove h), ?_⟩
    have hpend : ∀ c, (abstraction (s.remove cid)).pending c =
        if c = cid then none else (abstraction s).pending c := pending_remove cid
    cases t with
    | token tok =>
      have ho : tok.holding.owner = r := mem_of_subset_single hauth
        (by simp [Template.signatories, TestToken.signatories])
      have ha : tok.holding.instrumentId.admin = r := mem_of_subset_single hauth
        (by simp [Template.signatories, TestToken.signatories])
      have hensT := hens _ _ hl
      simp only [Template.ensure, TestToken.ensure, Bool.and_eq_true, decide_eq_true_eq,
        Option.isNone_iff_eq_none] at hensT
      have hA : abstraction (s.remove cid) =
          { free := Escrow.credit (abstraction s).free tok.holding.instrumentId.admin
              tok.holding.instrumentId (-tok.holding.amount)
            pending := (abstraction s).pending
            nextId := s.nextId } := by
        apply Escrow.State.ext
        · funext q j; dsimp only
          rw [free_remove hwf hl, Escrow.credit_eq]
          simp only [freeOf, ho, ← ha]
          split <;> grind
        · funext c
          rw [hpend]
          split
          · rename_i h; subst h; simp [abstraction, hl, transferOf?]
          · rfl
        · rfl
      have hfunds : tok.holding.amount ≤ (abstraction s).free tok.holding.instrumentId.admin
          tok.holding.instrumentId := by
        have h0 := free_nonneg hwf' (fun c t' h => hens _ _ (State.lookup_remove h))
          tok.holding.instrumentId.admin tok.holding.instrumentId
        rw [hA] at h0
        simp only [Escrow.credit_eq, and_self, ite_true] at h0
        grind
      rw [hA, ← ha]
      have := Escrow.Step.burn (abstraction s) tok.holding.instrumentId tok.holding.amount
        (abstraction s).nextId hensT.1 hfunds (Nat.le_refl _)
      exact this
    | tokenTransferOffer o =>
      have hs : o.transfer.sender = r := mem_of_subset_single hauth
        (by simp [Template.signatories, TestToken.signatories])
      have ha : o.transfer.instrumentId.admin = r := mem_of_subset_single hauth
        (by simp [Template.signatories, TestToken.signatories])
      have hA : abstraction (s.remove cid) =
          { free := (abstraction s).free, pending := Escrow.drop (abstraction s).pending cid,
            nextId := s.nextId } := by
        apply Escrow.State.ext
        · funext q j; dsimp only; rw [free_remove hwf hl]; simp [freeOf]; grind
        · funext c; rw [hpend]; rfl
        · rfl
      rw [hA, ← hs]
      exact Escrow.Step.burnOffer _ _ _ _ (hs.trans ha.symm)
        (by simp [abstraction, hl, transferOf?]) (Nat.le_refl _)
    | tokenRules rules =>
      have hA : abstraction (s.remove cid) = abstraction s := by
        apply Escrow.State.ext
        · funext q j; rw [free_remove hwf hl]; simp [freeOf]; grind
        · funext c
          rw [hpend]
          split
          · rename_i h; subst h; simp [abstraction, hl, transferOf?]
          · rfl
        · rfl
      rw [hA]
      exact Escrow.stutter' _ _
  | exercise cid ch =>
    obtain ⟨t', hl₁, hauth⟩ := exec1_exercise_ok hc
    obtain ⟨t, as, hl₀, hb, rfl⟩ := exec1_exercise_run hc
    obtain rfl : t = t' := Option.some.inj (hl₀.symm.trans hl₁)
    have single : ∀ {x : Party}, x ∈ Choices.controllers t ch → x = r :=
      fun hx => mem_of_subset_single hauth hx
    have hpo : ∀ {o : TokenTransferOffer}, s.lookup cid = some (.tokenTransferOffer o) →
        (abstraction s).pending cid = some o.transfer := fun h => by
      simp [abstraction, h, transferOf?]
    cases ch with
    | TransferFactory_PublicFetch expectedAdmin actor =>
      cases t with
      | tokenRules rr =>
        simp [Choices.body, Choice.body, Choices.consuming, Choice.consuming,
          TokenRules.transferFactory_publicFetch] at hb
        obtain ⟨rfl, -⟩ := hb
        exact ⟨hens, Escrow.stutter' _ _⟩
      | _ => simp [Choices.body, Choice.body] at hb
    | TransferInstruction_Withdraw =>
      cases t with
      | tokenTransferOffer o =>
        have hr : o.transfer.sender = r := single (by simp [Choices.controllers, Choice.controllers])
        simp only [Choices.body, Choice.body, Choices.consuming, Choice.consuming, ite_true,
          TokenTransferOffer.transferInstruction_withdraw] at hb
        obtain ⟨_, s₁, _, _, hr', hp, -⟩ := Update.bind_ok hb
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
        obtain ⟨_, s₁', _, _, hcr, hp', -⟩ := Update.bind_ok hr'
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
        obtain ⟨rfl, -, -, hensT, -⟩ := Update.create_ok hcr
        refine ⟨ens_settle hens hensT, ?_⟩
        show Escrow.Step _ _ (abstraction ((s.remove cid).add
          (.token ⟨⟨o.transfer.sender, o.transfer.instrumentId, o.transfer.amount, none⟩⟩)).2)
        rw [abstraction_settle hwf hl₀, ← hr]
        exact Escrow.Step.withdraw _ _ _ _ (hpo hl₀) (Nat.le_succ _)
      | _ => simp [Choices.body, Choice.body] at hb
    | TransferInstruction_Reject =>
      cases t with
      | tokenTransferOffer o =>
        have hr : o.transfer.receiver = r := single (by simp [Choices.controllers, Choice.controllers])
        simp only [Choices.body, Choice.body, Choices.consuming, Choice.consuming, ite_true,
          TokenTransferOffer.transferInstruction_reject] at hb
        obtain ⟨_, s₁, _, _, hr', hp, -⟩ := Update.bind_ok hb
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
        obtain ⟨_, s₁', _, _, hcr, hp', -⟩ := Update.bind_ok hr'
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
        obtain ⟨rfl, -, -, hensT, -⟩ := Update.create_ok hcr
        refine ⟨ens_settle hens hensT, ?_⟩
        show Escrow.Step _ _ (abstraction ((s.remove cid).add
          (.token ⟨⟨o.transfer.sender, o.transfer.instrumentId, o.transfer.amount, none⟩⟩)).2)
        rw [abstraction_settle hwf hl₀, ← hr]
        exact Escrow.Step.reject _ _ _ _ (hpo hl₀) (Nat.le_succ _)
      | _ => simp [Choices.body, Choice.body] at hb
    | TransferInstruction_Accept =>
      cases t with
      | tokenTransferOffer o =>
        have hr : o.transfer.receiver = r := single (by simp [Choices.controllers, Choice.controllers])
        simp only [Choices.body, Choice.body, Choices.consuming, Choice.consuming, ite_true,
          TokenTransferOffer.transferInstruction_accept] at hb
        obtain ⟨_, s₁, _, _, hr', hp, -⟩ := Update.bind_ok hb
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
        obtain ⟨_, s₁', _, _, hcr, hp', -⟩ := Update.bind_ok hr'
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
        obtain ⟨rfl, -, -, hensT, -⟩ := Update.create_ok hcr
        refine ⟨ens_settle hens hensT, ?_⟩
        show Escrow.Step _ _ (abstraction ((s.remove cid).add
          (.token ⟨⟨o.transfer.receiver, o.transfer.instrumentId, o.transfer.amount, none⟩⟩)).2)
        rw [abstraction_settle hwf hl₀, ← hr]
        exact Escrow.Step.accept _ _ _ _ (hpo hl₀) (Nat.le_succ _)
      | _ => simp [Choices.body, Choice.body] at hb
    | TransferInstruction_Update extraActors =>
      cases t with
      | tokenTransferOffer o =>
        simp only [Choices.body, Choice.body, TokenTransferOffer.transferInstruction_update] at hb
        obtain ⟨_, _, _, _, hr', -, -⟩ := Update.bind_ok hb
        simp at hr'
      | _ => simp [Choices.body, Choice.body] at hb
    | TransferFactory_Transfer expectedAdmin transfer =>
      cases t with
      | tokenRules rr =>
        have hr : transfer.sender = r := single (by simp [Choices.controllers, Choice.controllers])
        simp only [Choices.body, Choice.body, Choices.consuming, Choice.consuming,
          Bool.false_eq_true, ite_false] at hb
        obtain ⟨_, s₁, _, _, hx, hp, -⟩ := Update.bind_ok hb
        obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
        simp only [TokenRules.transferFactory_transfer] at hx
        obtain ⟨_, x₁, _, _, h1, h2, -⟩ := Update.bind_ok hx
        obtain ⟨-, hx₁⟩ := requireMatchExpected_ok h1; subst x₁
        obtain ⟨_, x₂, _, _, h3, h4, -⟩ := Update.bind_ok h2
        obtain ⟨-, hx₂⟩ := require_ok h3; subst x₂
        obtain ⟨_, x₃, _, _, h5, h6, -⟩ := Update.bind_ok h4
        obtain ⟨hpos, hx₃⟩ := require_ok h5; subst x₃
        obtain ⟨_, x₄, _, _, h7, h8, -⟩ := Update.bind_ok h6
        have hx₄ := assertDeadlineExceeded_ok h7; subst x₄
        obtain ⟨_, x₅, _, _, h9, h10, -⟩ := Update.bind_ok h8
        have hx₅ := assertWithinDeadline_ok h9; subst x₅
        obtain ⟨_, s₂, _, _, h11, h12, -⟩ := Update.bind_ok h10
        obtain ⟨hn₂, hoff₂, hens₂⟩ := consumeHoldingAmount_frame h11
        have hwf₂ := (consumeHoldingAmount_ok (P := fun _ _ => false) hwf h11).1
        have hfree₂ : ∀ q j, (abstraction s₂).free q j = (abstraction s).free q j -
            (if transfer.sender = q ∧ transfer.instrumentId = j then transfer.amount else 0) :=
          fun q j => by
            have := (consumeHoldingAmount_okW (countsUnlocked_freeOf q j) hwf h11).2
            simp only [abstraction]; rw [this]; simp
        have hpend₂ := pending_eq_of_offers hoff₂
        simp only [decide_eq_true_eq] at hpos
        have hensAdd : ∀ {tok : TestToken}, Template.ensure tok = true →
            ∀ c t', (s₂.add tok).2.lookup c = some t' → Template.ensure t' = true := by
          intro tok htok c t' hl
          rcases State.lookup_add hl with hl' | ⟨-, rfl⟩
          · rcases hens₂ c t' hl' with h | h
            · exact hens _ _ h
            · exact h
          · exact htok
        split at h12
        · rename_i hself
          obtain ⟨_, _, _, _, hcr, hp', -⟩ := Update.bind_ok h12
          obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
          obtain ⟨rfl, -, -, hensT, -⟩ := Update.create_ok hcr
          refine ⟨hensAdd hensT, ?_⟩
          have hA : abstraction (s₂.add (.token { holding := { transferHoldingView transfer with
              lock := none } })).2 =
              { free := (abstraction s).free, pending := (abstraction s).pending,
                nextId := s₂.nextId + 1 } := by
            apply Escrow.State.ext
            · funext q j; dsimp only
              rw [free_add, hfree₂]
              simp [freeOf, transferHoldingView]; grind
            · funext c
              rw [pending_add hwf₂, hpend₂]
              split
              · rename_i h; subst h
                simp [transferOf?, abstraction, State.lookup_none_of_wf hwf hn₂]
              · rfl
            · rfl
          rw [hA]
          exact Escrow.Step.stutter _ _ _ (Nat.le_trans hn₂ (Nat.le_succ _))
        · rename_i hother
          obtain ⟨_, _, _, _, hcr, hp', -⟩ := Update.bind_ok h12
          obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
          obtain ⟨rfl, -, -, hensT, -⟩ := Update.create_ok hcr
          have hens' := hensAdd hensT
          refine ⟨hens', ?_⟩
          have hA : abstraction (s₂.add (.tokenTransferOffer { transfer })).2 =
              { free := Escrow.credit (abstraction s).free transfer.sender transfer.instrumentId
                  (-transfer.amount)
                pending := Escrow.put (abstraction s).pending s₂.nextId transfer
                nextId := s₂.nextId + 1 } := by
            apply Escrow.State.ext
            · funext q j; dsimp only
              rw [free_add, hfree₂, Escrow.credit_eq]
              simp only [freeOf]
              split <;> grind
            · funext c
              rw [pending_add hwf₂, hpend₂]
              simp only [Escrow.put]
              split <;> rfl
            · rfl
          have hfunds : transfer.amount ≤ (abstraction s).free transfer.sender transfer.instrumentId := by
            have h0 := free_nonneg hwf' hens' transfer.sender transfer.instrumentId
            rw [hA] at h0
            simp only [Escrow.credit_eq, and_self, ite_true] at h0
            grind
          rw [hA, ← hr]
          exact Escrow.Step.instruct _ _ _ _ hn₂ (Nat.lt_succ_self _) (Ne.symm hother) hpos hfunds
      | _ => simp [Choices.body, Choice.body] at hb


/-- Every contract on a reachable ledger satisfies its template's `ensure`. -/
theorem reachable_ens {s : State} (h : Reachable TestToken Choice s) :
    ∀ c t, s.lookup c = some t → Template.ensure t = true := by
  induction h with
  | empty => intro c t hl; simp [State.lookup, State.empty] at hl
  | step c hprev hc ih => exact (step_escrow (reachable_wf hprev) ih hc).1

/-- **Transfers refine the escrow spec (Stage 1).** Every commit on a
reachable ledger is one step of the escrow system, taken by the commit's
requester. -/
theorem refines {s s' : State} {c : Commit TestToken Choice} {tx : Action}
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    Escrow.Step (abstraction s) c.requester (abstraction s') :=
  (step_escrow (reachable_wf hs) (reachable_ens hs) hc).2


/-! ### Corollary: a transfer is settled at most once

Derived from `refines`. The argument across the commits between the two
settlements uses only the escrow spec (`Escrow.Step.settled`): whatever
those commits are, a settled id never becomes pending again. Only the two
settling commits themselves are looked at in the code. -/

namespace Escrow

theorem Step.nextId_le {A A' : State} {p : Party} (h : Step A p A') : A.nextId ≤ A'.nextId := by
  cases h with
  | instruct _ _ _ hfresh hn => exact Nat.le_of_lt (Nat.lt_of_le_of_lt hfresh hn)
  | mintOffer _ _ _ _ hfresh hn => exact Nat.le_of_lt (Nat.lt_of_le_of_lt hfresh hn)
  | stutter _ _ hn | accept _ _ _ _ hn | reject _ _ _ _ hn | withdraw _ _ _ _ hn
  | mint _ _ _ _ hn | burn _ _ _ _ _ hn | burnOffer _ _ _ _ _ hn => exact hn

/-- A step makes pending only what was pending, or a fresh id. -/
theorem Step.pending_new {A A' : State} {p : Party} (h : Step A p A') {c : ContractId}
    {t : Transfer} (hp : A'.pending c = some t) : A.pending c = some t ∨ A.nextId ≤ c := by
  cases h with
  | instruct cid _ _ hfresh =>
    simp only [put] at hp; split at hp
    · rename_i hc; subst hc; exact Or.inr hfresh
    · exact Or.inl hp
  | mintOffer cid _ _ _ hfresh =>
    simp only [put] at hp; split at hp
    · rename_i hc; subst hc; exact Or.inr hfresh
    · exact Or.inl hp
  | accept cid | reject cid | withdraw cid | burnOffer cid =>
    simp only [drop] at hp; split at hp
    · cases hp
    · exact Or.inl hp
  | stutter | mint | burn => exact Or.inl hp

/-- **A settled id stays settled.** An id below the fresh-id counter that is
not pending is not pending after any step. -/
theorem Step.settled {A A' : State} {p : Party} (h : Step A p A') {c : ContractId}
    (hp : A.pending c = none) (hc : c < A.nextId) :
    A'.pending c = none ∧ c < A'.nextId := by
  refine ⟨?_, Nat.lt_of_lt_of_le hc h.nextId_le⟩
  cases hp' : A'.pending c with
  | none => rfl
  | some t =>
    rcases h.pending_new hp' with h' | h'
    · rw [hp] at h'; cases h'
    · exact absurd hc (Nat.not_lt_of_le h')

end Escrow

/-- The choices that settle a transfer instruction: accept, reject, withdraw.
Model: the three outcomes of a pending transfer -/
def Settles (ch : Choice) : Prop :=
  ch = .TransferInstruction_Accept ∨ ch = .TransferInstruction_Reject ∨
    ch = .TransferInstruction_Withdraw

theorem reachable_follows {s s' : State} (hs : Reachable TestToken Choice s)
    (hf : Follows TestToken Choice s s') : Reachable TestToken Choice s' := by
  induction hf with
  | refl => exact hs
  | step c h _ ih => exact ih (Reachable.step c hs h)

/-- Across any commits, a settled id stays settled. -/
theorem follows_settled {s s' : State} (hs : Reachable TestToken Choice s)
    (hf : Follows TestToken Choice s s') {cid : ContractId}
    (hp : (abstraction s).pending cid = none) (hc : cid < s.nextId) :
    (abstraction s').pending cid = none := by
  induction hf with
  | refl => exact hp
  | step c h₁ _ ih =>
    have := (refines hs h₁).settled hp hc
    exact ih (Reachable.step c hs h₁) this.1 this.2

/-- A settling commit settles an offer that was pending, and afterwards its id
is settled. -/
theorem settle_run {s s' : State} {c : Commit TestToken Choice} {tx : Action} (hwf : s.WF)
    (hc : applyCommit s c = .ok (s', tx)) {cid : ContractId} {ch : Choice}
    (hcmd : c.cmd = .exercise cid ch) (hch : Settles ch) :
    (∃ t, (abstraction s).pending cid = some t) ∧
      (abstraction s').pending cid = none ∧ cid < s'.nextId := by
  obtain ⟨r, now, cmd⟩ := c
  simp only at hcmd; subst hcmd
  simp only [applyCommit] at hc
  obtain ⟨t, as, hl, hb, -⟩ := exec1_exercise_run hc
  cases t with
  | tokenTransferOffer o =>
    have hlt : cid < s.nextId := by simpa using hwf.2 _ (State.mem_of_lookup hl)
    rcases hch with rfl | rfl | rfl
    all_goals
      simp only [Choices.body, Choice.body, Choices.consuming, Choice.consuming, ite_true,
        TokenTransferOffer.transferInstruction_accept,
        TokenTransferOffer.transferInstruction_reject,
        TokenTransferOffer.transferInstruction_withdraw] at hb
      obtain ⟨_, s₁, _, _, hr', hp, -⟩ := Update.bind_ok hb
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp
      obtain ⟨_, s₁', _, _, hcr, hp', -⟩ := Update.bind_ok hr'
      obtain ⟨-, rfl, -⟩ := Update.pure_ok hp'
      obtain ⟨rfl, -⟩ := Update.create_ok hcr
      refine ⟨⟨o.transfer, by simp [abstraction, hl, transferOf?]⟩, ?_,
        Nat.lt_succ_of_lt hlt⟩
      rw [pending_add (State.wf_remove hwf cid), pending_remove]
      have : cid ≠ (s.remove cid).nextId := Nat.ne_of_lt hlt
      simp [this]
  | _ =>
    rcases hch with rfl | rfl | rfl <;> simp [Choices.body, Choice.body] at hb

/-- **Settled at most once (corollary of `refines`).** Once a commit has
settled the offer `cid` (accepted, rejected or withdrawn it), no later commit
settles `cid` again, whatever happens in between. In particular, an offer
cannot be accepted twice. -/
theorem settle_once {s₀ s₁ s₂ s₃ : State} {c₁ c₂ : Commit TestToken Choice} {tx₁ tx₂ : Action}
    {cid : ContractId} {ch₁ ch₂ : Choice}
    (hs : Reachable TestToken Choice s₀)
    (h₁ : applyCommit s₀ c₁ = .ok (s₁, tx₁)) (hc₁ : c₁.cmd = .exercise cid ch₁) (hch₁ : Settles ch₁)
    (hf : Follows TestToken Choice s₁ s₂)
    (h₂ : applyCommit s₂ c₂ = .ok (s₃, tx₂)) (hc₂ : c₂.cmd = .exercise cid ch₂)
    (hch₂ : Settles ch₂) : False := by
  have hs₁ := Reachable.step c₁ hs h₁
  obtain ⟨-, hp₁, hlt₁⟩ := settle_run (reachable_wf hs) h₁ hc₁ hch₁
  have hp₂ := follows_settled hs₁ hf hp₁ hlt₁
  have hs₂ := reachable_follows hs₁ hf
  obtain ⟨⟨t, ht⟩, -⟩ := settle_run (reachable_wf hs₂) h₂ hc₂ hch₂
  rw [hp₂] at ht; cases ht

end Stage1
