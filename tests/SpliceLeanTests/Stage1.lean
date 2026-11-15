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

end Stage1.Tests
