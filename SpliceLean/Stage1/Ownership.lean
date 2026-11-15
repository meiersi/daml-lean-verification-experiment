import SpliceLean.Stage1.TestTokenV1

/-!
# Stage 1: balance changes, and ownership (PROPOSED, awaiting review)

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
* exercise: per choice, one clause each (none mirrored yet).

Model: the reviewed balance-change characterisation (docs/stage1-ownership.md) -/
def balanceDelta (s : State) (q : Party) (i : InstrumentId) : Cmd → Decimal
  | .create t => amountOf q i t
  | .archive cid _ =>
    match s.lookup cid with
    | some t => -amountOf q i t
    | none => 0
  | .fetch .. => 0
  | .exercise _ ch _ => nomatch ch

/-- **Balance changes (Stage 1), PROPOSED.** A valid commit on a reachable
ledger changes every party's balance of every instrument by exactly
`balanceDelta`.
Model: the ownership property of EXPERIMENT.md, awaiting review -/
theorem balance_change (q : Party) (i : InstrumentId) {s s' : State}
    {c : Commit TestToken Choice} {tx : Action}
    (_hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    balance q i s' = balance q i s + balanceDelta s q i c.cmd := by
  sorry -- pending property

end Stage1
