import SpliceLean.Stage2.TestTokenV2

/-!
# Stage 2: every choice body is lawful

As for Stage 1: every body is built from the ledger primitives, so every
successful run has the effect of its actions, and the generic commit-level
facts of `LedgerEffect.lean` hold for Stage 2.
-/

namespace Stage2

open Daml Ledger

theorem lawful_fetchAndArchiveLockedToken (i : InstrumentId) (a : Account) (cid : ContractId) :
    (fetchAndArchiveLockedToken i a cid : Update Token).Lawful := by
  unfold fetchAndArchiveLockedToken
  repeat (first
    | with_reducible exact lawful_require' _ _ _ _
    | with_reducible exact lawful_require _ _
    | lawful_step)

theorem lawful_fetchAndArchiveUnlockedToken (i : InstrumentId) (a : Account) (cid : ContractId) :
    (fetchAndArchiveUnlockedToken i a cid : Update Token).Lawful := by
  unfold fetchAndArchiveUnlockedToken
  repeat (first
    | with_reducible exact lawful_require' _ _ _ _
    | with_reducible exact lawful_assertDeadlineExceeded _ _
    | lawful_step)

theorem lawful_inputCheck (c : InputCheck) (i : InstrumentId) (a : Account) (cid : ContractId) :
    (c.run i a cid).Lawful := by
  cases c
  · exact lawful_fetchAndArchiveLockedToken i a cid
  · exact lawful_fetchAndArchiveUnlockedToken i a cid

theorem lawful_sumAndArchiveHoldings (c : InputCheck) (i : InstrumentId) (a : Account) :
    ∀ l : List ContractId, (sumAndArchiveHoldings c i a l).Lawful
  | [] => by unfold sumAndArchiveHoldings; lawful
  | cid :: l => by
    have ih := lawful_sumAndArchiveHoldings c i a l
    unfold sumAndArchiveHoldings
    repeat (first
      | with_reducible exact ih
      | with_reducible exact lawful_inputCheck _ _ _ _
      | lawful_step)

/-- `lawful`, with the Daml helpers and the Stage 2 helpers. -/
macro "lawful2" : tactic => `(tactic| repeat (first
  | with_reducible exact lawful_require _ _
  | with_reducible exact lawful_require' _ _ _ _
  | with_reducible exact lawful_requireMatchExpected _ _ _
  | with_reducible exact lawful_assertDeadlineExceeded _ _
  | with_reducible exact lawful_assertWithinDeadline _ _
  | with_reducible exact lawful_sumAndArchiveHoldings _ _ _ _
  | lawful_step))

theorem lawful_debitHoldings (c : InputCheck) (o : TokenTransferOffer) :
    (debitHoldings c o).Lawful := by
  unfold debitHoldings; lawful2

theorem lawful_createLockedInputs (t : Transfer) : (createLockedInputs t).Lawful := by
  unfold createLockedInputs; lawful2

theorem lawful_unlockUnlessExpired (o : TokenTransferOffer) : (unlockUnlessExpired o).Lawful := by
  unfold unlockUnlessExpired unlockTokenTransferOffer; lawful2

theorem lawful_transferFactory_transfer (admin : Party) (t : Transfer) :
    (transferFactory_transfer admin t).Lawful := by
  unfold transferFactory_transfer
  repeat (first
    | with_reducible exact lawful_debitHoldings _ _
    | with_reducible exact lawful_createLockedInputs _
    | with_reducible exact lawful_require' _ _ _ _
    | with_reducible exact lawful_assertDeadlineExceeded _ _
    | with_reducible exact lawful_assertWithinDeadline _ _
    | lawful_step)

instance : LawfulChoices TestToken Choice where
  body_lawful cid t ch := by
    cases t <;> cases ch <;> simp only [Choices.body, Choice.body] <;>
      repeat (first
        | with_reducible exact lawful_transferFactory_transfer _ _
        | with_reducible exact lawful_debitHoldings _ _
        | with_reducible exact lawful_unlockUnlessExpired _
        | with_reducible exact lawful_requireMatchExpected _ _ _
        | with_reducible exact lawful_assertDeadlineExceeded _ _
        | with_reducible exact lawful_assertWithinDeadline _ _
        | lawful_step)

end Stage2
