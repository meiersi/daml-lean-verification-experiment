# Stage 1: ownership, and its key lemma

**Agreed and proved (2026-11-15).** The property is `Stage1.ownership`, and it
is pinned. Its proof rests on the key lemma `Stage1.balance_change`, the exact
per-command form that this document proposed and that was agreed clause by
clause. `balance_change` is not pinned: as a lemma, the axiom pin of
`ownership` covers it. But it is where the code is analysed, and any change to
it or to `balanceDelta` is a change to how `ownership` is established. Both
are in [`SpliceLean/Stage1/Ownership.lean`](../SpliceLean/Stage1/Ownership.lean).
(Since 2026-11-15, `balanceDelta` is gone: it was `weightDelta (ownedBy q i)`
written out a second time, and `balance_change` is now stated with that. The
clauses are the same.)
The ledger model is in [`SpliceLean/Ledger.lean`](../SpliceLean/Ledger.lean),
and the templates are in
[`SpliceLean/Stage1/TestTokenV1.lean`](../SpliceLean/Stage1/TestTokenV1.lean).

Why the lemma is needed: `ownership` speaks of one party and only bounds what
other parties' commits do. A proof has to know what each choice does to every
balance, and that is the strengthened, exact statement `balance_change`. A
direct proof of `ownership` would redo the same body analysis with a weaker
invariant.

The rest of this document is the proposal as reviewed, kept for the record.

This is the fourth version. History (2026-11-15):

1. Consent node by node, in an open world.
2. A constraint on (ACS before, transaction, ACS after), with a closed package
   set and single-requester commits.
3. Single-command commits.
4. After the maintainer's review: an exact **balance change per choice**, a
   "supply change characterisation" of the choices. The maintainer first
   asked for "a party's balance does not change in a commit by someone
   else". That is false, because accepting an offer moves the sender's
   balance (counterexample: the ported Daml test `test_transfer_AcceptV1`).
   So the statement says exactly how each choice changes each balance.

## The statement

```lean
def amountOf (q : Party) (i : InstrumentId) (t : TestToken) : Decimal :=
  match holdingView? t with
  | some h => if h.owner = q ∧ h.instrumentId = i then h.amount else 0
  | none => 0

def balance (q : Party) (i : InstrumentId) (s : State) : Decimal :=
  (s.active.map fun (_, t) => amountOf q i t).sum

def balanceDelta (s : State) (q : Party) (i : InstrumentId) : Cmd → Decimal
  | .create t => amountOf q i t
  | .archive cid _ => match s.lookup cid with
    | some t => -amountOf q i t
    | none => 0
  | .fetch .. => 0
  | .exercise _ ch _ => nomatch ch   -- one clause per choice, see below

theorem balance_change (q : Party) (i : InstrumentId) {s s' : State}
    {c : Commit TestToken Choice} {tx : Action}
    (_hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    balance q i s' = balance q i s + balanceDelta s q i c.cmd
```

- **Balance.** `q`'s balance of instrument `i` is the total amount of `q`'s
  holdings for `i`, locked or not. Holdings are as in the `Holding`
  interface: a `Token` holds its `holding`, and a `TokenTransferOffer` is a
  holding of its sender for the offered amount (`transferHoldingView`).
- **The theorem.** Every successful commit changes every balance by exactly
  `balanceDelta`, which is computed from the command and the ACS before.
  There is no hypothesis about the requester. The statement covers every
  party, the requester included.

## The clauses of `balanceDelta`

The ledger-level commands are in the statement now. Each choice adds one
clause when it is mirrored, and these are the planned clauses, up for review
now. `a` is the transfer's amount and `I` its instrument. `[q = x ∧ i = I]`
stands for `a` if `q = x` and `i = I`, and for 0 otherwise.

| Command | `balanceDelta s q i` | Why (to be proved) |
|---|---|---|
| `create t` | `+amountOf q i t` | the new holding |
| `archive cid` | `−amountOf q i (s.lookup cid)` | the archived holding |
| `fetch` | `0` | |
| `TransferFactory_Transfer` (sender) | `0` | the inputs, all owned by the sender in `I` (T:264-266), are replaced by the change plus the offer (or the self-transfer token), which add up to the same |
| `TransferInstruction_Accept` on offer `o` (receiver) | `[q = receiver ∧ i = I] − [q = sender ∧ i = I]` | the offer is consumed and the receiver's token created (T:83-91) |
| `TransferInstruction_Reject` on `o` (receiver) | `0` | the offer becomes an unlocked token of the sender's (T:72-78) |
| `TransferInstruction_Withdraw` on `o` (sender) | `0` | the same (T:64-70) |
| `TransferInstruction_Update` | `0` | it always fails (T:80-81), so the theorem holds vacuously |
| `TransferFactory_PublicFetch` | `0` | |

I would write each choice clause in the code form of its holdings, not as a
literal number. For example, Accept's clause is
`amountOf q i (receiver's token) − amountOf q i (offer)`, and Reject's is
`amountOf q i (sender's token) − amountOf q i (offer)`. Each clause then
reads as "what is created minus what is consumed". The numbers in the table
are what those expressions simplify to.

## What follows from it

- **Ownership.** Take a commit whose requester `r` is not `p`. `p`'s balance
  changes only in one case: `r` accepts an offer that `p` sent to `r`, and
  then it falls by exactly that offer's amount. Creates and archives of `p`'s
  holdings would need `p`'s signature, so with a single requester `r ≠ p`
  they fail. (That last step uses the authorization check, not
  `balanceDelta` alone.) I'd state this as a corollary, `ownership`, once
  `Accept` is mirrored, since it names the `Accept` choice. Until then the
  corollary is "`r ≠ p` implies `balanceDelta s p i c.cmd = 0`".
- **Supply.** Summed over all parties, `balanceDelta` is zero for every
  exercise. So supply changes only through a root `create` or `archive` of a
  holding. With a single requester that means the admin minting to or burning
  from itself.

## Deliberately left out

- **Deadlines**, as decided.
- **Which holdings change.** A balance is a total, so splitting or merging
  holdings with the same total is invisible. The earlier multiset version
  would see it.

## Open question

**Reachability.** `_hs : Reachable …` is not expected to be needed for
Stage 1, because the claim is about one step. Keep it for the form the brief
asks for and for later stages?

## Status (end of Stage 1)

- **`balance_change` is proved** for every Stage 1 command and choice, with
  the clauses as planned. Axioms: `[propext, Classical.choice, Quot.sound]`.
  It is pinned.
- **`ownership` is proved** as a corollary of `balance_change` and the
  authorization checks (`Ownership.lean`, end of file):

  ```lean
  theorem ownership (p : Party) (i : InstrumentId) ...
      (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx))
      (hp : c.requester ≠ p) :
      balance p i s' = balance p i s ∨
      ∃ cid actors o, c.cmd = .exercise cid .TransferInstruction_Accept actors ∧
        s.lookup cid = some (.tokenTransferOffer o) ∧
        o.transfer.sender = p ∧ o.transfer.receiver = c.requester ∧ o.transfer.instrumentId = i ∧
        balance p i s' = balance p i s - o.transfer.amount
  ```

  In words: in a commit by someone else, `p`'s balance is unchanged, unless
  the requester accepts an offer that `p` sent them, and then it falls by
  exactly the offered amount. The doc described it in words before; this
  exact wording is new and **awaits review**. It is not pinned yet.
- **The happy-path transfer runs in Lean** (`tests/SpliceLeanTests/Stage1.lean`):
  the admin mints and transfers to alice, alice sends bob 10, and bob accepts.
  Every ported Daml test has a Lean counterpart.

## Total supply (agreed and pinned 2026-11-15)

In [`SpliceLean/Stage1/Supply.lean`](../SpliceLean/Stage1/Supply.lean):

```lean
def supplyOf (i : InstrumentId) (t : TestToken) : Decimal :=
  match holdingView? t with
  | some h => if h.instrumentId = i then h.amount else 0
  | none => 0

def supply (i : InstrumentId) (s : State) : Decimal :=
  (s.active.map fun (_, t) => supplyOf i t).sum

theorem total_supply (i : InstrumentId) ...
    (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    supply i s' = supply i s ∨
    c.requester = i.admin ∧
      ((∃ t, c.cmd = .create t ∧ supply i s' = supply i s + supplyOf i t) ∨
       (∃ cid actors t, c.cmd = .archive cid actors ∧ s.lookup cid = some t ∧
          supply i s' = supply i s - supplyOf i t))
```

In words: the supply of instrument `i` is the total amount of all holdings of
`i`, by every owner, locked or not. An open offer counts once, as its sender's
holding. A commit leaves it unchanged unless the commit is a root create or
archive of a holding of `i` submitted by `i`'s admin. In that case the supply
changes by exactly that holding's amount: minting or burning. No choice
changes supply.

**Proof.** The key lemma behind `ownership` is now stated for any weight over
(owner, instrument): `applyCommit_weight`, with `weightDelta`. Balance (owner
`q` and instrument `i`) and supply (instrument `i`, any owner) are two
instances of it. So the per-choice body analysis is done once for both.
`balance_change` is now derived from it, unchanged. For supply, every
exercise clause of `weightDelta` is zero, because each choice creates exactly
what it consumes, in the same instrument. A root create or archive of a
holding needs its signatories, among them the instrument admin. With one
requester (D9), that requester is the admin.

**What it relies on beyond Stage 1's choices:** D8 (closed package set). With
other vetted implementations of `Holding`, supply as defined here would count
their holdings too, and Stage 2 has to revisit it. See the fake-holding
question in the journal.

## Consent to offers (agreed 2026-11-15)

In [`SpliceLean/Stage1/Consent.lean`](../SpliceLean/Stage1/Consent.lean),
stated with `sorry -- pending property`:

```lean
-- Ledger.lean: a run keeps the history of commits and their transactions.
inductive Run : List (Commit × Action) → State → Prop
  | empty : Run [] State.empty
  | step (c) : Run hist s → applyCommit s c = .ok (s', tx) → Run (hist ++ [(c, tx)]) s'

def Creates (tx : Action) (cid : ContractId) (t : TestToken) : Prop :=
  Action.create cid t ∈ tx.nodes

def NamesTransfer (cmd : Cmd) (transfer : Transfer) : Prop :=
  cmd = .create (.tokenTransferOffer { transfer }) ∨
  ∃ rulesCid expectedAdmin actors,
    cmd = .exercise rulesCid (.TransferFactory_Transfer expectedAdmin transfer) actors

theorem offer_consent (hrun : Run TestToken Choice hist s)
    (hl : s.lookup cid = some (.tokenTransferOffer o)) :
    ∃ c tx, (c, tx) ∈ hist ∧ Creates tx cid (.tokenTransferOffer o) ∧
      c.requester = o.transfer.sender ∧ NamesTransfer c.cmd o.transfer
```

In words: every active offer was created by a commit in the ledger's history
that its **sender submitted** and whose command named **exactly the offer's
transfer** (receiver, amount, instrument, deadlines). The command either
created the offer directly or instructed the transfer through the factory,
which checked the deadlines at the time.

**Why it is needed.** `ownership` says that a commit by someone else lowers
`p`'s balance only by accepting an offer from `p`. `offer_consent` says that
`p` asked for exactly that offer. Together they give the brief's "consent
given through a contract they signed" across the two steps of a transfer.
This is the first property that needs reachability for more than unique ids.
It is about history, so it is stated over `Run` (reachability with the list
of commits), not over a single step.

**Why I expect it to hold.** An offer's signatories are its sender and the
instrument admin.
- A root create of an offer needs both, so with a single requester (D9) the
  requester is the sender (who must then also be the admin).
- The only choice that creates an offer is `TransferFactory_Transfer`. Its
  controller is the transfer's sender, and it creates the offer from the
  choice argument, unchanged.
- Offers are never modified, and contract ids are never reused, so the
  commit that created an active offer is in the history.

**Proof (done).** Induction on `Run`. The step needs a new key lemma, proved per
command and choice in the same style as `applyCommit_weight`: every contract
active after a commit was either active before or is created in its
transaction, and every offer created in a transaction comes from a command
that names its transfer, with the sender as actor or requester.

**Questions.**
1. Is the strength right? It pins the exact transfer, not just "the sender
   submitted something". I could weaken it to the sender alone, but naming
   the transfer is what makes it consent to *these terms*.
2. `NamesTransfer` lists the two commands that can ask for an offer. That is
   a fact about this code's choices, not a ledger rule. Adding a choice that
   creates offers would mean extending it, and that would be a change to the
   reviewed statement. Is that acceptable, or would you prefer a formulation
   that doesn't enumerate choices? (One option: "the sender was the requester
   or an actor of an exercise enclosing the create". That is closer to
   authorization, weaker on terms.)

## Commands without actors (proposed 2026-11-15, awaiting review)

**Why.** The maintainer asked why `total_supply`'s archive branch left the
actors existential instead of tying them to the admin. They could not be:
`Cmd.archive cid actors` and `Cmd.exercise cid ch actors` took the actors
from the submitter, and `exec1` only checked them set-equal to the
controllers, so `[admin, admin]` was as good as `[admin]`. That freedom was a
modelling mistake. The Ledger API's `ExerciseCommand` names the template,
contract, choice and argument, and no actors
(`_refs/canton/community/ledger-api-proto/src/main/protobuf/com/daml/ledger/api/v2/commands.proto:L44-L63`);
the engine computes them as the controllers. Nor is there a fetch command.

**The model change** (`Ledger.lean`, agreed in chat):
- `Cmd` is `create c | archive cid | exercise cid ch`. Root `fetch` is gone.
- `exec1` takes the actors to be the signatories (archive) or the choice's
  controllers (exercise), and checks that the requester authorizes them. An
  exercise with no controllers fails with "no controllers". The transaction
  still records the actors.

**The revised statements** (pins updated in the same commit, to keep the gate
green; they await approval):

```lean
theorem ownership ... :
    balance p i s' = balance p i s ∨
    ∃ cid o, c.cmd = .exercise cid .TransferInstruction_Accept ∧
      s.lookup cid = some (.tokenTransferOffer o) ∧
      o.transfer.sender = p ∧ o.transfer.receiver = c.requester ∧ o.transfer.instrumentId = i ∧
      balance p i s' = balance p i s - o.transfer.amount

theorem total_supply (i : InstrumentId) ... :
    supply i s' = supply i s ∨
    c.requester = i.admin ∧ ∃ h : HoldingView, h.instrumentId = i ∧ h.owner = i.admin ∧
      ((∃ t, c.cmd = .create t ∧ holdingView? t = some h ∧
          supply i s' = supply i s + h.amount) ∨
       (∃ cid t, c.cmd = .archive cid ∧ s.lookup cid = some t ∧ holdingView? t = some h ∧
          supply i s' = supply i s - h.amount))

def NamesTransfer (cmd : Cmd) (transfer : Transfer) : Prop :=
  (cmd = .create (.tokenTransferOffer { transfer }) ∧
    transfer.sender = transfer.instrumentId.admin) ∨
  ∃ rulesCid,
    cmd = .exercise rulesCid (.TransferFactory_Transfer transfer.instrumentId.admin transfer)
```

What changed, besides dropping `actors`:
- `total_supply` now says *whose* holding is minted or burnt: one of `i`
  owned by `i.admin` (an offer counts as its sender's holding). The amount is
  that holding's view amount, so `supplyOf` no longer appears in the
  statement (it still defines `supply`).
- `NamesTransfer`: a direct create of an offer happens only when the sender
  is the instrument admin, and the factory's `expectedAdmin` is the
  transfer's instrument admin (the factory checks both: `TestTokenV1.lean`,
  `transferFactory_transfer`).
- `ownership`: only `actors` is dropped.

`rulesCid` stays existential: it is a real argument of the command. Tying it
to "a `TokenRules` of that admin, active before the commit" would need the
pre-state in the history, which D9/D10 will reshape anyway.

`balanceDelta` and `weightDelta` lose their `fetch` clause and the actors
argument; the clauses are otherwise unchanged (not pinned).
