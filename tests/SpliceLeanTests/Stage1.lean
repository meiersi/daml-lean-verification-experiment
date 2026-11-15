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

/-! ## The definitions of the proposed ownership statement, on real transitions -/

-- After minting, the admin holds one token, alice none; the mint creates it.
#guard match run [adminMint 1000], txOf [] (adminMint 1000) with
  | .ok s, .ok tx =>
    holdingsOf admin s == [⟨admin, instrId, 1000, none⟩] && (holdingsOf alice s).isEmpty &&
      createdTokens tx == [⟨admin, instrId, 1000, none⟩]
  | _, _ => false

end Stage1.Tests
