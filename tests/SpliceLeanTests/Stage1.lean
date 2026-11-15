import SpliceLean

/-!
# Stage 1: tests of the ledger model with the templates and zero choices

The happy-path transfer test follows once the transfer choices are mirrored.
Until then, these check that the model does what the Daml ledger does with
the templates alone: create, archive, and reject what Daml rejects.

Commits have a single requester (DEVIATIONS.md, D9). So the Daml tests'
`mint` (a create by owner and admin together) has no counterpart, and only
the admin can mint, to itself. Tokens reach other owners by transfer.
-/

namespace Stage1.Tests

open Ledger

def admin : Daml.Party := "admin"
def alice : Daml.Party := "alice"
def bob : Daml.Party := "bob"
def instrId : InstrumentId := ⟨admin, "X1"⟩

def tokenOf (owner : Daml.Party) (amount : Daml.Decimal) : TestToken :=
  .token ⟨⟨owner, instrId, amount, none⟩⟩

/-- Run commits in order from the empty ledger. -/
def run (cs : List (Commit TestToken Choice)) : Except Daml.Text State :=
  cs.foldlM (fun s c => (·.1) <$> applyCommit s c) State.empty

/-- The transaction of the last commit, after running the others. -/
def txOf (before : List (Commit TestToken Choice)) (c : Commit TestToken Choice) :
    Except Daml.Text Action := do
  let s ← run before
  return (← applyCommit s c).2

def errorOf {α} : Except Daml.Text α → Option Daml.Text
  | .ok _ => none
  | .error e => some e

/-- The admin mints to itself. -/
def adminMint (amount : Daml.Decimal) : Commit TestToken Choice :=
  ⟨admin, 0, .create (tokenOf admin amount)⟩

-- The admin can mint to itself; the token is active under id 0.
#guard match run [adminMint 1000] with
  | .ok s => s.lookup 0 == some (tokenOf admin 1000) && s.nextId == 1
  | .error _ => false

-- Nobody can mint to alice alone: alice and the admin are both signatories.
#guard errorOf (run [⟨alice, 0, .create (tokenOf alice 1000)⟩]) == some "missing authorization (create)"
#guard errorOf (run [⟨admin, 0, .create (tokenOf alice 1000)⟩]) == some "missing authorization (create)"

-- `ensure`: no non-positive amounts.
#guard errorOf (run [⟨admin, 0, .create (tokenOf admin 0)⟩]) == some "template precondition violated"

-- The admin can archive its own token; bob cannot, whatever actors he names.
#guard match run [adminMint 1000, ⟨admin, 0, .archive 0 [admin]⟩] with
  | .ok s => s.active.isEmpty
  | .error _ => false
#guard errorOf (run [adminMint 1000, ⟨bob, 0, .archive 0 [bob]⟩]) == some "actors are not the controllers"
#guard errorOf (run [adminMint 1000, ⟨bob, 0, .archive 0 [admin]⟩]) == some "missing authorization (archive)"

-- No double spend: an archived token cannot be archived again (in a later commit).
#guard errorOf (run [adminMint 1000, ⟨admin, 0, .archive 0 [admin]⟩, ⟨admin, 0, .archive 0 [admin]⟩])
  == some "contract not active"

/-! ## The definitions of the proposed statement, on real transitions -/

/-- Check `balance_change` on one commit, for the given parties. -/
def checkDelta (before : List (Commit TestToken Choice)) (c : Commit TestToken Choice)
    (qs : List Daml.Party) : Bool :=
  match run before, run (before ++ [c]) with
  | .ok s, .ok s' => qs.all fun q => balance q instrId s' == balance q instrId s + balanceDelta s q instrId c.cmd
  | _, _ => false

-- Minting: the admin's balance goes up by 1000, alice's stays 0.
#guard match run [adminMint 1000] with
  | .ok s => balance admin instrId s == 1000 && balance alice instrId s == 0
  | .error _ => false
#guard checkDelta [] (adminMint 1000) [admin, alice]
#guard checkDelta [adminMint 1000] (adminMint 5) [admin, alice]

-- Burning: the admin archives its token.
#guard checkDelta [adminMint 1000] ⟨admin, 0, .archive 0 [admin]⟩ [admin, alice]
#guard match run [adminMint 1000, ⟨admin, 0, .archive 0 [admin]⟩] with
  | .ok s => balance admin instrId s == 0
  | .error _ => false

/-! ## `TransferFactory_PublicFetch` -/

def rules : TestToken := .tokenRules ⟨admin⟩
def createRules : Commit TestToken Choice := ⟨admin, 0, .create rules⟩

-- Anyone can fetch the factory's view, as its actor; nothing changes.
#guard match run [createRules, ⟨bob, 0, .exercise 0 (.TransferFactory_PublicFetch admin bob) [bob]⟩] with
  | .ok s => s.lookup 0 == some rules
  | .error _ => false
#guard checkDelta [createRules, adminMint 1000]
  ⟨bob, 0, .exercise 0 (.TransferFactory_PublicFetch admin bob) [bob]⟩ [admin, bob]
-- The actor must be the submitter (its authority is needed).
#guard errorOf (run [createRules, ⟨bob, 0, .exercise 0 (.TransferFactory_PublicFetch admin alice) [alice]⟩])
  == some "missing authorization (exercise)"
-- On a token it is a wrongly typed exercise.
#guard errorOf (run [adminMint 1000, ⟨admin, 0, .exercise 0 (.TransferFactory_PublicFetch admin admin) [admin]⟩])
  == some "actors are not the controllers"

/-! ## `TransferInstruction_Withdraw` -/

/-- An offer from the admin to bob, which the admin alone can create (it is
both sender and instrument admin). -/
def adminOffer (amount : Daml.Decimal) : TestToken :=
  .tokenTransferOffer ⟨⟨admin, bob, amount, instrId, 0, 100, []⟩⟩
def createAdminOffer : Commit TestToken Choice := ⟨admin, 0, .create (adminOffer 10)⟩

-- The offer counts in the admin's balance, as a locked holding.
#guard match run [createAdminOffer] with
  | .ok s => balance admin instrId s == 10 && balance bob instrId s == 0
  | .error _ => false
-- The sender withdraws: the offer becomes an unlocked token of the sender's.
#guard match run [createAdminOffer, ⟨admin, 0, .exercise 0 .TransferInstruction_Withdraw [admin]⟩] with
  | .ok s => s.lookup 0 == none && s.lookup 1 == some (tokenOf admin 10)
  | .error _ => false
#guard checkDelta [createAdminOffer] ⟨admin, 0, .exercise 0 .TransferInstruction_Withdraw [admin]⟩ [admin, bob]
-- Only the sender can withdraw.
#guard errorOf (run [createAdminOffer, ⟨bob, 0, .exercise 0 .TransferInstruction_Withdraw [bob]⟩])
  == some "actors are not the controllers"
#guard errorOf (run [createAdminOffer, ⟨bob, 0, .exercise 0 .TransferInstruction_Withdraw [admin]⟩])
  == some "missing authorization (exercise)"

/-! ## `TransferInstruction_Reject` -/

-- The receiver rejects: the offer becomes an unlocked token of the sender's.
#guard match run [createAdminOffer, ⟨bob, 0, .exercise 0 .TransferInstruction_Reject [bob]⟩] with
  | .ok s => s.lookup 0 == none && s.lookup 1 == some (tokenOf admin 10)
  | .error _ => false
#guard checkDelta [createAdminOffer] ⟨bob, 0, .exercise 0 .TransferInstruction_Reject [bob]⟩ [admin, bob]
-- Only the receiver can reject.
#guard errorOf (run [createAdminOffer, ⟨admin, 0, .exercise 0 .TransferInstruction_Reject [admin]⟩])
  == some "actors are not the controllers"

/-! ## `TransferInstruction_Accept` -/

-- The receiver accepts: bob gets the offered 10, the admin's balance drops
-- by 10, in a commit the admin did not submit.
#guard match run [createAdminOffer, ⟨bob, 0, .exercise 0 .TransferInstruction_Accept [bob]⟩] with
  | .ok s => s.lookup 0 == none && s.lookup 1 == some (tokenOf bob 10) &&
      balance admin instrId s == 0 && balance bob instrId s == 10
  | .error _ => false
#guard checkDelta [createAdminOffer] ⟨bob, 0, .exercise 0 .TransferInstruction_Accept [bob]⟩ [admin, bob, alice]
-- Only the receiver can accept.
#guard errorOf (run [createAdminOffer, ⟨alice, 0, .exercise 0 .TransferInstruction_Accept [alice]⟩])
  == some "actors are not the controllers"
-- No deadline check (left out of the statement, as decided): accepting at
-- ledger time 1000, after `executeBefore` = 100, succeeds.
#guard match run [createAdminOffer, ⟨bob, 1000, .exercise 0 .TransferInstruction_Accept [bob]⟩] with
  | .ok s => balance bob instrId s == 10
  | .error _ => false

/-! ## `TransferInstruction_Update` -/

-- Always fails, even with the right controller.
#guard errorOf (run [createAdminOffer, ⟨admin, 0, .exercise 0 (.TransferInstruction_Update []) [admin]⟩])
  == some "V1.TransferInstruction_Update: not supported by TokenTransferOffer"

/-! ## `TransferFactory_Transfer`, and the happy path of a transfer

Following the ported Daml tests (`daml/stage1/.../TestTransferInstructionV1.daml`).
Their `setupTest` mints 1000 to alice with a two-party commit, which
single-requester commits cannot do (DEVIATIONS.md, D9). Here the admin mints
1000 to itself and transfers them to alice, who accepts. That runs the whole
transfer path once already. -/

def now : Daml.Time := 50

def transferSpec (sender receiver : Daml.Party) (amount : Daml.Decimal) (inputs : List HoldingCid) :
    Transfer :=
  ⟨sender, receiver, amount, instrId, 0, 100, inputs⟩

def transferCmd (sender : Daml.Party) (t : Transfer) : Commit TestToken Choice :=
  ⟨sender, now, .exercise 0 (.TransferFactory_Transfer admin t) [sender]⟩

/-- `setupTest`: rules (id 0); the admin's 1000 (id 1); its transfer to alice
(the offer is id 2); alice accepts (her token is id 3). -/
def setup : List (Commit TestToken Choice) :=
  [ createRules, adminMint 1000,
    transferCmd admin (transferSpec admin alice 1000 [.TokenCid 1]),
    ⟨alice, now, .exercise 2 .TransferInstruction_Accept [alice]⟩ ]

#guard match run setup with
  | .ok s => balance alice instrId s == 1000 && balance admin instrId s == 0 &&
      s.lookup 3 == some (tokenOf alice 1000)
  | .error _ => false

/-- `transferV1`: alice sends bob 10, funded by her holding (id 3). -/
def transferV1 : Transfer := transferSpec alice bob 10 [.TokenCid 3]

-- test_transfer_AcceptV1: the offer (id 5) and alice's change of 990 (id 4);
-- then bob accepts, and the holding changes owner.
#guard match run (setup ++ [transferCmd alice transferV1]) with
  | .ok s => s.lookup 4 == some (tokenOf alice 990) &&
      s.lookup 5 == some (.tokenTransferOffer ⟨transferV1⟩) &&
      balance alice instrId s == 1000 && balance bob instrId s == 0
  | .error _ => false
#guard match run (setup ++ [transferCmd alice transferV1, ⟨bob, now, .exercise 5 .TransferInstruction_Accept [bob]⟩]) with
  | .ok s => s.lookup 6 == some (tokenOf bob 10) &&
      balance alice instrId s == 990 && balance bob instrId s == 10
  | .error _ => false
-- Every step of the way, balances change by exactly `balanceDelta`.
#guard checkDelta setup (transferCmd alice transferV1) [admin, alice, bob]
#guard checkDelta (setup ++ [transferCmd alice transferV1])
  ⟨bob, now, .exercise 5 .TransferInstruction_Accept [bob]⟩ [admin, alice, bob]

-- test_transfer_RejectV1 and test_transfer_WithdrawV1: alice gets 10 back.
#guard match run (setup ++ [transferCmd alice transferV1, ⟨bob, now, .exercise 5 .TransferInstruction_Reject [bob]⟩]) with
  | .ok s => balance alice instrId s == 1000 && balance bob instrId s == 0
  | .error _ => false
#guard match run (setup ++ [transferCmd alice transferV1, ⟨alice, now, .exercise 5 .TransferInstruction_Withdraw [alice]⟩]) with
  | .ok s => balance alice instrId s == 1000 && (s.lookup 6 == some (tokenOf alice 10))
  | .error _ => false

-- test_transfer_singleStep_selfTransfer: completed at once, no offer.
#guard match run (setup ++ [transferCmd alice { transferV1 with receiver := alice }]) with
  | .ok s => s.lookup 5 == some (tokenOf alice 10) && balance alice instrId s == 1000
  | .error _ => false
#guard checkDelta setup (transferCmd alice { transferV1 with receiver := alice }) [admin, alice, bob]

-- The negative tests.
def transferError (t : Transfer) : Option Daml.Text := errorOf (run (setup ++ [transferCmd alice t]))
-- test_transfer_TransferV1_cannotUseLockedHoldings: an offer is a locked holding.
#guard errorOf (run (setup ++ [transferCmd alice transferV1,
    transferCmd alice (transferSpec alice bob 5 [.TokenTransferOfferCid 5])]))
  == some "'holding.lock' is not equal to 'expected value'."
-- test_transfer_TransferV1_wrongInstrumentId
#guard transferError { transferV1 with instrumentId := ⟨admin, "X2"⟩ }
  == some "'holding.instrumentId' is not equal to 'expected value'."
-- test_transfer_TransferV1_inputHoldingCids_noneGiven and _insufficientFunds
#guard transferError { transferV1 with inputHoldingCids := [] }
  == some "'input amount' is less than 'transfer.amount'."
#guard transferError { transferV1 with amount := 1001 }
  == some "'input amount' is less than 'transfer.amount'."
-- test_transfer_TransferV1_inputHoldingCids_wrongOwner: the rules token is
-- not a holding; the admin's spent token is gone; bob's would be the wrong owner.
#guard transferError { transferV1 with inputHoldingCids := [.TokenCid 1] } == some "contract not active"
-- test_transfer_TransferV1_inputHoldingCids_wrongAdmin
#guard transferError { transferV1 with instrumentId := ⟨bob, "X1"⟩ }
  == some "The requirement 'Instrument-admin must match the factory' was not met."
-- test_transfer_amount_negative
#guard transferError { transferV1 with amount := -1 }
  == some "The requirement 'Amount must be positive' was not met."
-- test_transfer_requestedAt and test_transfer_executeBefore
#guard transferError { transferV1 with requestedAt := 60 }
  == some "Ledger time is strictly before deadline 'Transfer.requestedAt'"
#guard transferError { transferV1 with executeBefore := 50 }
  == some "Ledger time is at or past deadline 'Transfer.executeBefore'"
-- Only the sender can instruct; a duplicate input fails (archived on first use).
#guard errorOf (run (setup ++ [⟨bob, now, .exercise 0 (.TransferFactory_Transfer admin transferV1) [alice]⟩]))
  == some "missing authorization (exercise)"
#guard transferError { transferV1 with inputHoldingCids := [.TokenCid 3, .TokenCid 3] } == some "contract not active"

/-! ## Total supply along the transfer scenario -/

def supplyAfter (cs : List (Commit TestToken Choice)) : Option Daml.Decimal :=
  match run cs with
  | .ok s => some (supply instrId s)
  | .error _ => none

-- Minting is the only way up; then every transfer step keeps the supply.
#guard supplyAfter [createRules] == some 0
#guard supplyAfter [createRules, adminMint 1000] == some 1000
#guard supplyAfter setup == some 1000
#guard supplyAfter (setup ++ [transferCmd alice transferV1]) == some 1000
#guard supplyAfter (setup ++ [transferCmd alice transferV1,
  ⟨bob, now, .exercise 5 .TransferInstruction_Accept [bob]⟩]) == some 1000
-- Burning: the admin archives its own token.
#guard supplyAfter [adminMint 1000, ⟨admin, 0, .archive 0 [admin]⟩] == some 0
-- Another instrument is unaffected.
#guard match run setup with
  | .ok s => supply ⟨admin, "X2"⟩ s == 0
  | .error _ => false

end Stage1.Tests
