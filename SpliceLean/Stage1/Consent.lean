import SpliceLean.Stage1.Supply

/-!
# Stage 1: consent to offers (PROPOSED, awaiting review)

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

/-- **Consent to offers (Stage 1), PROPOSED.** In any run from the empty
ledger, every active offer was created by a commit in the history that its
sender submitted and whose command named exactly its transfer. -/
theorem offer_consent {hist : List (Commit TestToken Choice × Action)} {s : State}
    (hrun : Run TestToken Choice hist s) {cid : ContractId} {o : TokenTransferOffer}
    (hl : s.lookup cid = some (.tokenTransferOffer o)) :
    ∃ c tx, (c, tx) ∈ hist ∧ Creates tx cid (.tokenTransferOffer o) ∧
      c.requester = o.transfer.sender ∧ NamesTransfer c.cmd o.transfer := by
  sorry -- pending property

end Stage1
