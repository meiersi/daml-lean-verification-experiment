import SpliceLean.Stage1.TestTokenV1

/-!
# Stage 1: every choice body is lawful

Each body is built from the ledger primitives, so every successful run has
the effect of its actions (`Ledger.Update.Lawful`). With the instance
`LawfulChoices TestToken Choice`, the generic commit-level facts of
`LedgerEffect.lean` hold for Stage 1.
-/

namespace Stage1

open Daml Ledger

theorem lawful_fetchHoldingView (hc : HoldingCid) : (fetchHoldingView hc : Update HoldingView).Lawful := by
  cases hc <;> (unfold fetchHoldingView; lawful)

theorem lawful_archiveHolding (hc : HoldingCid) : (archiveHolding hc : Update Unit).Lawful := by
  cases hc <;> (unfold archiveHolding; lawful)

theorem lawful_consumeInputs (sender : Party) (instr : InstrumentId) :
    ∀ l : List HoldingCid, (consumeInputs sender instr l : Update (List Decimal)).Lawful
  | [] => by unfold consumeInputs; lawful
  | hc :: l => by
    have ih := lawful_consumeInputs sender instr l
    unfold consumeInputs
    repeat (first
      | with_reducible exact ih
      | with_reducible exact lawful_requireMatchExpected _ _ _
      | with_reducible exact lawful_fetchHoldingView _
      | with_reducible exact lawful_archiveHolding _
      | lawful_step)

theorem lawful_consumeHoldingAmount (sender : Party) (l : List HoldingCid) (amount : Decimal)
    (instr : InstrumentId) :
    (consumeHoldingAmount sender l amount instr : Update (Option ContractId)).Lawful := by
  unfold consumeHoldingAmount
  repeat (first | with_reducible exact lawful_consumeInputs _ _ _ | lawful_step)

/-- `lawful`, with the Daml helpers and the Stage 1 helpers proved so far. -/
macro "lawful1" : tactic => `(tactic| repeat (first
  | with_reducible exact lawful_require _ _
  | with_reducible exact lawful_requireMatchExpected _ _ _
  | with_reducible exact lawful_assertDeadlineExceeded _ _
  | with_reducible exact lawful_assertWithinDeadline _ _
  | with_reducible exact lawful_fetchHoldingView _
  | with_reducible exact lawful_archiveHolding _
  | with_reducible exact lawful_consumeInputs _ _ _
  | with_reducible exact lawful_consumeHoldingAmount _ _ _ _
  | lawful_step))

instance : LawfulChoices TestToken Choice where
  body_lawful cid t ch := by
    cases t <;> cases ch <;>
      simp only [Choices.body, Choice.body, TokenRules.transferFactory_publicFetch,
        TokenTransferOffer.transferInstruction_withdraw, TokenTransferOffer.transferInstruction_reject,
        TokenTransferOffer.transferInstruction_accept, TokenTransferOffer.transferInstruction_update,
        TokenRules.transferFactory_transfer] <;>
      lawful1

end Stage1
