import SpliceLean.Stage1.TestTokenV1

/-!
# Stage 1: the ownership property (PROPOSED, awaiting review)

*An owner's holdings change only with that owner's consent, given directly or
through a contract they signed* (EXPERIMENT.md). Prose and rationale:
`docs/stage1-ownership.md`.

The statement constrains every state transition: an ACS before, a valid
commit with its transaction, and the ACS after. If the owner `p` is not the
commit's requester, then `p` consented only through the transfer offers `p`
signed, and the transition does only what those offers say. Some offers of
`p` are consumed. Each of them either returns its amount, unlocked, to `p`,
or pays it to its receiver. Nothing else about `p`'s holdings changes.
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

/-- The holdings of `p` in the ACS, as views (a multiset: order is
irrelevant, and the statement compares them up to permutation).
Model: "holding" as in the `Holding` interface, owned by its view's owner -/
def holdingsOf (p : Party) (s : State) : List HoldingView :=
  s.active.filterMap fun (_, c) => (holdingView? c).filter (·.owner == p)

/-- Every node of a transaction, in execution order.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L417-L418 -/
def nodes : List Action → List Action
  | [] => []
  | a :: as =>
    a :: ((match a with
      | .exercise _ _ _ _ _ cs => nodes cs
      | _ => []) ++ nodes as)

/-- The holdings the transaction creates as `Token`s, as views.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L61 -/
def createdTokens (tx : List Action) : List HoldingView :=
  (nodes tx).filterMap fun
    | .create _ (.token t) => some t.holding
    | _ => none

/-- A holding of `owner` for the transfer's instrument and amount, unlocked:
what an offer pays out (to the receiver) or returns (to the sender).
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L83-L87 -/
def settledHolding (transfer : Transfer) (owner : Party) : HoldingView where
  owner := owner
  instrumentId := transfer.instrumentId
  amount := transfer.amount
  lock := none

/-- **Ownership (Stage 1), PROPOSED.** In a reachable ACS `s`, let a valid
commit `c`, whose requester is not `p`, produce the transaction `tx` and the
ACS `s'`. Then there are transfers `accepted` and `rejected`, all sent by `p`,
such that:

1. `p`'s holdings before, plus the `rejected` amounts returned to `p`
   unlocked, are `p`'s holdings after, plus the offers of all those transfers
   (which were consumed);
2. among the tokens the transaction creates are the `accepted` amounts,
   each paid to its receiver.

Model: the ownership property of EXPERIMENT.md, awaiting review -/
theorem ownership (p : Party) {s s' : State} {c : Commit TestToken Choice} {tx : List Action}
    (_hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx))
    (hp : c.requester ≠ p) :
    ∃ accepted rejected : List Transfer,
      (∀ t ∈ accepted ++ rejected, t.sender = p) ∧
      (holdingsOf p s ++ rejected.map (settledHolding · p)).Perm
        (holdingsOf p s' ++ (accepted ++ rejected).map transferHoldingView) ∧
      ∃ others, (createdTokens tx).Perm
        (accepted.map (fun t => settledHolding t t.receiver) ++ others) := by
  sorry -- pending property

end Stage1
