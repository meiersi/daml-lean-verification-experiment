import SpliceLean

/-!
# Stage 1: tests of the ledger model with the templates and zero choices

The happy-path transfer test follows once the transfer choices are mirrored.
Until then, these check that the model does what the Daml ledger does with
the templates alone: mint (`TestTokenV1_RegistryV1.mint`, a create by owner
and admin), archive, and reject what Daml rejects.
-/

namespace Stage1.Tests

open Ledger

def admin : Daml.Party := "admin"
def alice : Daml.Party := "alice"
def bob : Daml.Party := "bob"
def instrId : InstrumentId := ⟨admin, "X1"⟩

def aliceToken (amount : Daml.Decimal) : Contract TestToken :=
  .target (.token ⟨⟨alice, instrId, amount, none⟩⟩)

/-- Run commits in order from the empty ledger. -/
def run (cs : List (Commit TestToken Choice)) : Except Daml.Text State :=
  cs.foldlM (fun s c => (·.1) <$> applyCommit s c) State.empty

def isOk {α} : Except Daml.Text α → Bool
  | .ok _ => true
  | .error _ => false

def errorOf {α} : Except Daml.Text α → Option Daml.Text
  | .ok _ => none
  | .error e => some e

/-- `mint`: owner and admin create a token. -/
def mint (amount : Daml.Decimal) : Commit TestToken Choice :=
  ⟨[alice, admin], 0, [.create (aliceToken amount)]⟩

-- Minting works, and the token is active under id 0.
#guard match run [mint 1000] with
  | .ok s => s.lookup 0 == some (aliceToken 1000) && s.nextId == 1
  | .error _ => false

-- Owner and admin together can archive it.
#guard match run [mint 1000, ⟨[alice, admin], 0, [.archive 0 [alice, admin]]⟩] with
  | .ok s => s.active.isEmpty
  | .error _ => false

-- Neither can mint alone: both are signatories.
#guard errorOf (run [⟨[alice], 0, [.create (aliceToken 1000)]⟩]) == some "missing authorization (create)"
#guard errorOf (run [⟨[admin], 0, [.create (aliceToken 1000)]⟩]) == some "missing authorization (create)"

-- `ensure`: no non-positive amounts.
#guard errorOf (run [⟨[alice, admin], 0, [.create (aliceToken 0)]⟩]) == some "template precondition violated"

-- The owner alone cannot archive; nor can bob, even with the admin.
#guard errorOf (run [mint 1000, ⟨[alice], 0, [.archive 0 [alice, admin]]⟩]) == some "missing authorization (archive)"
#guard errorOf (run [mint 1000, ⟨[bob, admin], 0, [.archive 0 [bob, admin]]⟩]) == some "actors are not the controllers"

-- No double spend: an archived token cannot be archived again.
#guard errorOf (run [mint 1000,
    ⟨[alice, admin], 0, [.archive 0 [alice, admin], .archive 0 [alice, admin]]⟩]) == some "contract not active"

-- Delegation through other code: alice signs a contract that lets bob act
-- with her authority. The admin's authority still has to come from somewhere,
-- so bob alone cannot archive alice's token through it ...
def aliceDelegation : Contract TestToken := .other ⟨[alice], [bob], 7⟩

#guard errorOf (run [mint 1000, ⟨[alice], 0, [.create aliceDelegation]⟩,
    ⟨[bob], 0, [.exerciseOther 1 0 [bob] false [.archive 0 [alice, admin]]]⟩])
  == some "missing authorization (archive)"

-- ... but bob and the admin together can, as the actors of a choice on it:
-- alice consented by signing it. (The consequences run with the actors and
-- the contract's signatories as authorizers, not the requesters.)
#guard isOk (run [mint 1000, ⟨[alice], 0, [.create aliceDelegation]⟩,
    ⟨[bob, admin], 0, [.exerciseOther 1 0 [bob, admin] false [.archive 0 [alice, admin]]]⟩])
#guard errorOf (run [mint 1000, ⟨[alice], 0, [.create aliceDelegation]⟩,
    ⟨[bob, admin], 0, [.exerciseOther 1 0 [bob] false [.archive 0 [alice, admin]]]⟩])
  == some "missing authorization (archive)"

/-! ## The definitions of the proposed ownership statement, on real transactions -/

/-- The transaction of the last commit, after running the others. -/
def txOf (before : List (Commit TestToken Choice)) (c : Commit TestToken Choice) :
    Except Daml.Text (List Action) := do
  let s ← run before
  return (← applyCommit s c).2

def consentPoints (p : Daml.Party) (tx : List Action) : List (Option Action) :=
  (nodes tx).filterMap fun (path, n) =>
    if changesHoldingOf p n then some (consentPoint p path n) else none

-- Minting changes one holding of alice, and her consent is direct (no
-- consent point; she is a requester). It changes no holding of the admin.
#guard match txOf [] (mint 1000) with
  | .ok tx => (consentPoints alice tx).map Option.isNone == [true] && (consentPoints admin tx).isEmpty
  | .error _ => false

-- Archiving through alice's delegation: one holding of alice changes, and the
-- consent point is the exercise on the contract she signed.
#guard match txOf [mint 1000, ⟨[alice], 0, [.create aliceDelegation]⟩]
    ⟨[bob, admin], 0, [.exerciseOther 1 0 [bob, admin] false [.archive 0 [alice, admin]]]⟩ with
  | .ok tx => match consentPoints alice tx with
    | [some (.exercise 1 (.other _) _ _ _ _)] => true
    | _ => false
  | .error _ => false

end Stage1.Tests
