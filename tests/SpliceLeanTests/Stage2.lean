import SpliceLean

/-!
# Stage 2: the V1 transfer path of TestTokenV2, run in the mirror

Following the ported Daml tests (`daml/stage2/.../TestTransferInstructionV1.daml`
and `Findings.daml`), with single-requester commits (DEVIATIONS.md, D9): the
admin mints to alice by offer, alice accepts, then sends bob 10.
-/

namespace Stage2.Tests

open Ledger

def admin : Daml.Party := "admin"
def alice : Daml.Party := "alice"
def bob : Daml.Party := "bob"
def instrId : InstrumentId := ⟨admin, "X2"⟩
def day : Daml.RelTime := 24 * 60 * 60 * 1000000

def run (cs : List (Commit TestToken Choice)) : Except Daml.Text State :=
  cs.foldlM (fun s c => (·.1) <$> applyCommit s c) State.empty

def errorOf {α} : Except Daml.Text α → Option Daml.Text
  | .ok _ => none
  | .error e => some e

/-- The amount of the token with this id, if it is one, with its owner and
whether it is locked. -/
def tokenAt (s : State) (cid : ContractId) : Option (Option Daml.Party × Daml.Decimal × Bool) :=
  match s.lookup cid with
  | some (.token t) => some (t.holding.account.owner, t.holding.amount, t.holding.lock.isSome)
  | _ => none

def isOffer (s : State) (cid : ContractId) : Bool :=
  match s.lookup cid with
  | some (.tokenTransferOffer _) => true
  | _ => false

/-- Rules (id 0); the admin offers alice 1000 (offer id 1); alice accepts
(her token is id 2). -/
def setup : List (Commit TestToken Choice) :=
  [ ⟨admin, 0, .create (.tokenRules ⟨admin⟩)⟩,
    ⟨admin, 0, .exercise 0 (.TokenRules_OfferMint (basicAccount alice) 1000 instrId 0)⟩,
    ⟨alice, 0, .exercise 1 .TransferInstruction_Accept⟩ ]

#guard match run setup with
  | .ok s => tokenAt s 2 == some (some alice, 1000, false) && !isOffer s 1
  | .error _ => false

/-- alice sends bob 10, from her token 2, deadline in 7 days. -/
def transferV1 : TransferV1 := ⟨alice, bob, 10, instrId, 0, 7 * day, [2]⟩
def transferCmd (now : Daml.Time) (t : TransferV1) : Commit TestToken Choice :=
  ⟨t.sender, now, .exercise 0 (.TransferFactory_Transfer admin t)⟩

-- Instruct: alice's change 990 (id 3), the locked 10 (id 4), the offer (id 5).
#guard match run (setup ++ [transferCmd 0 transferV1]) with
  | .ok s => tokenAt s 3 == some (some alice, 990, false) &&
      tokenAt s 4 == some (some alice, 10, true) && isOffer s 5
  | .error _ => false

-- Accept: the locked token goes, bob gets 10 (id 6).
#guard match run (setup ++ [transferCmd 0 transferV1, ⟨bob, 0, .exercise 5 .TransferInstruction_Accept⟩]) with
  | .ok s => tokenAt s 4 == none && tokenAt s 6 == some (some bob, 10, false) && !isOffer s 5
  | .error _ => false

-- Reject and withdraw before the deadline: alice gets 10 back unlocked (id 6).
#guard match run (setup ++ [transferCmd 0 transferV1, ⟨bob, 0, .exercise 5 .TransferInstruction_Reject⟩]) with
  | .ok s => tokenAt s 4 == none && tokenAt s 6 == some (some alice, 10, false)
  | .error _ => false
#guard match run (setup ++ [transferCmd 0 transferV1, ⟨alice, 0, .exercise 5 .TransferInstruction_Withdraw⟩]) with
  | .ok s => tokenAt s 4 == none && tokenAt s 6 == some (some alice, 10, false)
  | .error _ => false

-- Only the receiver accepts; only the sender withdraws.
#guard errorOf (run (setup ++ [transferCmd 0 transferV1, ⟨alice, 0, .exercise 5 .TransferInstruction_Accept⟩]))
  == some "missing authorization (exercise)"
#guard errorOf (run (setup ++ [transferCmd 0 transferV1, ⟨bob, 0, .exercise 5 .TransferInstruction_Withdraw⟩]))
  == some "missing authorization (exercise)"

-- A transfer to oneself completes at once: no offer, alice keeps 1000.
#guard match run (setup ++ [transferCmd 0 { transferV1 with receiver := alice }]) with
  | .ok s => tokenAt s 3 == some (some alice, 990, false) && tokenAt s 4 == none &&
      tokenAt s 5 == some (some alice, 10, false)
  | .error _ => false

-- Negative: insufficient funds, wrong instrument, lock in the future.
#guard errorOf (run (setup ++ [transferCmd 0 { transferV1 with amount := 2000 }]))
  == some "'inputAmount + mintAmount' is less than 'transfer.amount'."
#guard errorOf (run (setup ++ [transferCmd 0 { transferV1 with instrumentId := ⟨admin, "BAD"⟩ }]))
  == some "'inputHolding.instrumentId' is not equal to 'expectedInstrumentId'."
#guard errorOf (run (setup ++ [transferCmd 0 { transferV1 with requestedAt := 1 }]))
  == some "Ledger time is strictly before deadline 'transfer.requestedAt'"

-- B1 fixed: no instructing after the deadline.
#guard errorOf (run (setup ++ [transferCmd (8 * day) { transferV1 with requestedAt := 0, executeBefore := day }]))
  == some "Ledger time is at or past deadline 'transfer.executeBefore'"

-- B2 fixed: after the deadline, no accept; a withdraw leaves the locked token,
-- which alice can then spend as an input (its lock has expired).
#guard errorOf (run (setup ++ [transferCmd 0 transferV1, ⟨bob, 8 * day, .exercise 5 .TransferInstruction_Accept⟩]))
  == some "Ledger time is at or past deadline 'transfer.executeBefore'"
#guard match run (setup ++ [transferCmd 0 transferV1, ⟨alice, 8 * day, .exercise 5 .TransferInstruction_Withdraw⟩]) with
  | .ok s => tokenAt s 4 == some (some alice, 10, true) && !isOffer s 5
  | .error _ => false
#guard match run (setup ++ [transferCmd 0 transferV1,
    transferCmd (8 * day) ⟨alice, alice, 1000, instrId, 8 * day, 15 * day, [3, 4]⟩,
    ⟨bob, 8 * day, .exercise 5 .TransferInstruction_Reject⟩]) with
  | .ok s => tokenAt s 4 == none && !isOffer s 5
  | .error _ => false

-- B3 fixed: a mint offer can be rejected, and no holding is created.
#guard match run [⟨admin, 0, .create (.tokenRules ⟨admin⟩)⟩,
    ⟨admin, 0, .exercise 0 (.TokenRules_OfferMint (basicAccount bob) 5 instrId 0)⟩,
    ⟨bob, 0, .exercise 1 .TransferInstruction_Reject⟩] with
  | .ok s => s.active.length == 1
  | .error _ => false


/-! ## The escrow abstraction along the scenario (proposal) -/

/-- Free amount of `p`, the lock under 4 and whether 5 is pending, after `cs`. -/
def escrowAfter (cs : List (Commit TestToken Choice)) (p : Daml.Party) :
    Option (Daml.Decimal × Option Escrow.LockEntry × Bool) :=
  match run cs with
  | .ok s => some ((abstraction s).free p instrId, (abstraction s).locked 4,
      ((abstraction s).pending 5).isSome)
  | .error _ => none

-- instruct: alice has 990 free, 10 locked until the deadline, and 5 is pending.
#guard escrowAfter (setup ++ [transferCmd 0 transferV1]) alice
  == some (990, some ⟨alice, instrId, 10, some (7 * day)⟩, true)
-- accept: bob has 10 free; the lock and the instruction are gone.
#guard escrowAfter (setup ++ [transferCmd 0 transferV1, ⟨bob, 0, .exercise 5 .TransferInstruction_Accept⟩]) bob
  == some (10, none, false)
-- withdraw after the deadline: the instruction is gone, the lock stays (expired).
#guard escrowAfter (setup ++ [transferCmd 0 transferV1, ⟨alice, 8 * day, .exercise 5 .TransferInstruction_Withdraw⟩]) alice
  == some (990, some ⟨alice, instrId, 10, some (7 * day)⟩, false)

end Stage2.Tests
