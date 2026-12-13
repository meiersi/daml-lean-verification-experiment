import SpliceLean.Daml.Prelude
import SpliceLean.Daml.Helpers
import SpliceLean.Ledger
import SpliceLean.LedgerLemmas
import SpliceLean.LedgerEffect
import SpliceLean.Stage1.TestTokenV1
import SpliceLean.Stage1.Lawful
import SpliceLean.Stage1.Holdings
import SpliceLean.Stage1.Bodies
import SpliceLean.Stage1.Ownership
import SpliceLean.Stage1.Supply
import SpliceLean.Stage1.Consent
import SpliceLean.Stage1.Escrow
import SpliceLean.Stage2.TestTokenV2
import SpliceLean.Stage2.Lawful
import SpliceLean.Stage2.Escrow
import SpliceLean.Sidequest.SupplyModel
import SpliceLean.Sidequest.OwnershipModel
import SpliceLean.Sidequest.DetailedOwnershipModel
import SpliceLean.Sidequest.Refinement

/-!
# SpliceLean

Lean mirror of Splice's Daml code, on a Lean model of the Daml ledger, with
proofs of ownership properties. See `docs/EXPERIMENT.md` and `AGENTS.md`.
Imports go above this comment.
-/
