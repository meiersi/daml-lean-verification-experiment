import SpliceLean.Stage1.TestTokenV1

/-!
# Stage 1: the ownership property (PROPOSED, awaiting review)

*An owner's holdings change only with that owner's consent, given directly or
through a contract they signed* (EXPERIMENT.md). Prose, rationale and open
questions: `docs/stage1-ownership.md`.

The statement looks at every node of every transaction that can happen on a
reachable ledger and *changes a holding* of the owner `p`: it creates one (the
holding goes up), or consumes one (it goes down). For each such node it finds
where `p`'s consent came from, the **consent point**: the innermost exercise,
among the node itself and the exercises enclosing it, that runs on `p`'s
signature without `p` being an actor. Then:

* **No consent point.** `p` consented directly: `p` is a requester of the
  commit.
* **An exercise on another template's contract** that `p` signed. That
  contract's code is not mirrored, so this is consent through a contract
  `p` signed, and nothing more can be said.
* **An exercise on a `TokenTransferOffer` that `p` sent**, by someone else.
  Then the exercise consumes the offer and does exactly one of two things:
  pays the offered amount of the offered instrument to the offer's receiver,
  or returns it, unlocked, to `p`. Nothing else.
* **Anything else is ruled out.** In particular, no choice on a `Token` or on
  `TokenRules` ever changes `p`'s holdings on `p`'s signature alone.
-/

namespace Stage1

open Daml Ledger

/-- `view` of the `Holding` interface, closed over its two implementations;
`none` for a contract that is not a holding.
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L32-L33 -/
def holdingView? : Contract TestToken → Option HoldingView
  | .target (.token t) => some t.holding                                       -- T:33
  | .target (.tokenTransferOffer o) => some (transferHoldingView o.transfer)  -- T:48-49
  | _ => none

/-- The contract is a holding owned by `p`.
Model: "holding" as in the `Holding` interface: its view's owner -/
def isHoldingOf (p : Party) (c : Contract TestToken) : Bool :=
  match holdingView? c with
  | some h => h.owner == p
  | none => false

/-- Every node of a transaction, in execution order, each with the exercises
enclosing it, outermost first.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L417-L418 -/
def nodesWithin (path : List Action) : List Action → List (List Action × Action)
  | [] => []
  | a :: as =>
    (path, a) ::
      ((match a with
        | .exercise _ _ _ _ _ cs => nodesWithin (path ++ [a]) cs
        | _ => []) ++
      nodesWithin path as)

/-- The nodes of a transaction, with their enclosing exercises.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L417-L418 -/
def nodes (tx : List Action) : List (List Action × Action) := nodesWithin [] tx

/-- The node changes a holding of `p`: it creates one, or consumes one.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L102 -/
def changesHoldingOf (p : Party) : Action → Bool
  | .create _ c => isHoldingOf p c
  | .exercise _ c _ _ consuming _ => consuming && isHoldingOf p c
  | .fetch .. => false

/-- An exercise that runs on `p`'s signature without `p` acting: `p` signed
the input contract and is not an actor. Below it, `p`'s authority comes from
`p`'s signature on that contract.
Spec: cf-docs/docs-main/overview/reference/ledger-model-detailed.mdx:L751 -/
def runsOnSignatureOf (p : Party) : Action → Bool
  | .exercise _ c _ actors _ _ => p ∈ c.signatories && p ∉ actors
  | _ => false

/-- Where `p`'s consent to the node came from: the innermost of the node and
its enclosing exercises that runs on `p`'s signature, or `none` if there is
none (then `p`'s authority comes from the commit's requesters).
Model: consent point, after cf-docs' authorization context (ledger-model-detailed.mdx:L745-L779) -/
def consentPoint (p : Party) (path : List Action) (n : Action) : Option Action :=
  (path ++ [n]).reverse.find? (runsOnSignatureOf p)

/-- A holding of `owner` for the transfer's instrument and amount, unlocked:
what the offer pays out (to the receiver) or returns (to the sender).
Daml: splice/token-standard/examples/splice-test-token-v1/daml/Splice/Testing/Tokens/TestTokenV1.daml:L83-L87 -/
def settledHolding (transfer : Transfer) (owner : Party) : HoldingView where
  owner := owner
  instrumentId := transfer.instrumentId
  amount := transfer.amount
  lock := none

/-- What an exercise may do on `p`'s behalf, through a contract `p` signed:
anything, for another template's contract; for an offer `p` sent, consume it
and either pay the offered amount to the receiver or return it to `p`.
Model: the reviewed content of the ownership property (docs/stage1-ownership.md) -/
def OnOwnersBehalf (p : Party) : Action → Prop
  | .exercise _ (.other _) _ _ _ _ => True
  | .exercise _ (.target (.tokenTransferOffer o)) _ _ consuming cs =>
    o.transfer.sender = p ∧ consuming = true ∧
      ((∃ cid, cs = [.create cid (.target (.token ⟨settledHolding o.transfer o.transfer.receiver⟩))]) ∨
       (∃ cid, cs = [.create cid (.target (.token ⟨settledHolding o.transfer o.transfer.sender⟩))]))
  | _ => False

/-- **Ownership (Stage 1), PROPOSED.** On a reachable ledger, every node of a
valid commit that changes a holding of `p` has `p`'s consent: directly, as a
requester, or through a contract `p` signed, on which the exercise does only
what that contract says.
Model: the ownership property of EXPERIMENT.md, awaiting review -/
theorem ownership (p : Party) {s s' : State} {c : Commit TestToken Choice} {tx : List Action}
    (_hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx))
    {path : List Action} {n : Action} (hn : (path, n) ∈ nodes tx)
    (hchange : changesHoldingOf p n = true) :
    match consentPoint p path n with
    | none => p ∈ c.requesters
    | some e => OnOwnersBehalf p e := by
  sorry -- pending property

end Stage1
