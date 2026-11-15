# Stage 1: transfers refine an escrow spec (agreed, proved, pinned)

Proposed 2026-11-15, and proved the same day so that the maintainer can judge
its value ("I'm not sure on the ROI of this model, but I think it's worth
seeing the proof to know better"). The Lean is in
[`SpliceLean/Stage1/Escrow.lean`](../SpliceLean/Stage1/Escrow.lean). Nothing
was pinned at first. **Agreed and pinned 2026-11-15** ("OK, let's pin it"),
together with the corollary `settle_once`.

## Why

The maintainer asked which theorems are good high-level characterisations of
"transfers work as expected". The three pinned properties each answer one
question: `ownership` (whose commit can lower my balance), `offer_consent`
(where an offer comes from), `total_supply` (who can change supply). Further
single properties were on the table ("accepted exactly once", "the receiver
gets exactly the amount"). Each is a row in a checklist; none says "this is
how transfers behave".

The proposal: define a small **escrow system** that states the expected
behaviour directly, and prove that the token code, seen through an
abstraction function, only ever takes steps of it.

## The escrow system

**State.** For each party and instrument a *free* balance; a set of
*pending* transfers, keyed by id; the next fresh id.

**Steps**, each taken by one party:

| Step | Taken by | Precondition | Effect |
|---|---|---|---|
| `instruct cid t` | `t.sender` | `cid` fresh; sender ≠ receiver; `0 < amount ≤ free sender` | free sender −= amount; `cid ↦ t` pending |
| `accept cid t` | `t.receiver` | `cid ↦ t` pending | receiver's free += amount; `cid` settled |
| `reject cid t` | `t.receiver` | `cid ↦ t` pending | sender's free += amount; `cid` settled |
| `withdraw cid t` | `t.sender` | `cid ↦ t` pending | sender's free += amount; `cid` settled |
| `mint i a` | `i.admin` | `0 < a` | admin's free += a |
| `burn i a` | `i.admin` | `0 < a ≤ admin's free` | admin's free −= a |
| `mintOffer cid t` | `t.sender` = admin | `cid` fresh; `0 < amount` | `cid ↦ t` pending |
| `burnOffer cid t` | `t.sender` = admin | `cid ↦ t` pending | `cid` settled |
| `stutter` | anyone | | nothing |

"Fresh" means at or above the fresh-id counter. Every step may advance the
counter, and never lowers it, so a settled id can never become pending
again.

**Abstraction function** (`abstraction`). Free balances are the `Token`s
(every `Token` is unlocked: its `ensure` requires `lock = none`). Pending
transfers are the `TokenTransferOffer`s, by contract id, with their
`transfer`. The counter is the ledger's `nextId`. `TokenRules` contracts are
invisible.

**The theorem.**

```lean
theorem refines (hs : Reachable TestToken Choice s) (hc : applyCommit s c = .ok (s', tx)) :
    Escrow.Step (abstraction s) c.requester (abstraction s')
```

Every commit on a reachable ledger is one escrow step, taken by the commit's
requester. With `abstraction State.empty = Escrow.State.init` (proved), every
run of the ledger is a run of the escrow system.

## What follows from it, by reading the table

- **Consent.** Only the sender can make its amounts pending (`instruct`), and
  only the sender or the receiver can settle them. The admin acts only on its
  own amounts.
- **Exactness.** Accepting moves exactly the pending amount to the receiver.
  Rejecting or withdrawing returns exactly that amount to the sender. Nothing
  else changes.
- **Once.** A pending transfer is settled by exactly one of `accept`,
  `reject`, `withdraw` (or `burnOffer`), and can never be settled again:
  settling removes it, and ids are fresh. This is the "accepted at most once"
  property asked about, for every outcome.
- **Escrow.** While pending, the amount is in neither party's free balance:
  the sender cannot spend it (`instruct` and `burn` need free funds), and it
  cannot be lost.
- **No overdraft.** `instruct` and `burn` need enough free funds.
- **Nothing arrives unasked.** A party's total (free plus what it has
  pending as sender) rises only in its own steps. A reject moves the
  sender's amount from pending back to free, so its total is unchanged.

The pinned properties stay useful next to it. `ownership` and
`offer_consent` speak about *commands*: which command accepted, and that the
command named exactly the transfer. `refines` speaks about *behaviour* and
says nothing about commands. `total_supply` sums over all parties, which the
abstract state (a function on all parties) does not express. I would keep all
three pinned, with `refines` as the headline.

## What it deliberately does not say

- **Which holdings.** How amounts are split into tokens is invisible: a
  transfer to oneself, which merges or splits holdings, is a `stutter`.
- **Deadlines.** As decided, they are out. In particular `accept` has no time
  condition, matching the code (finding 1).
- **Privacy, results, the factory.** Out of scope (D5, D4); `TokenRules`
  is invisible.
- **Liveness.** `refines` says the code does nothing *outside* the spec, not
  that it can do everything *in* it. The converse ("every allowed escrow step
  can be carried out by some commit") is a separate, later theorem. It needs
  reachability invariants, such as "every pending offer can be withdrawn".

## Design choices to review

1. **`stutter` is allowed for anyone.** It covers fetches, a transfer to
   oneself, and creating or archiving `TokenRules`. Requiring the stutter's
   party to be someone in particular would add nothing.
2. **`mintOffer` and `burnOffer`.** They exist because the admin can create
   or archive an offer from itself directly: it signs both roles. Leaving
   them out would make the theorem false. The alternative would be to show
   these as `mint` followed by `instruct`, which is two steps for one commit.
3. **Ids in the abstract state.** Pending transfers are keyed by the offer's
   contract id, and the abstract state carries the fresh-id counter. That
   makes "once" a property of the spec. Without ids, the abstract state would
   be a multiset of transfers, and "once" would not be expressible.
4. **The step does not say which command took it.** That is the usual form of
   refinement. The command-level facts stay in `ownership` and
   `offer_consent`.
5. **What to pin.** Proposed: `Escrow.State`, `Escrow.Step` (with `credit`,
   `put`, `drop`), `freeOf`, `abstraction`, the statement of `refines`, and
   its axioms.

## The proof, and what it cost

`refines` is proved without `sorry`; axioms `[propext, Classical.choice,
Quot.sound]`. It needed the three pieces planned below. The plan was:

By cases on the command, as for the other properties, reusing `body_spec`.
It needs three things that are not there yet:

- **Free balances as a weight.** `weightOf` filters by owner and instrument
  only, so it counts offers too. The filter would take the whole holding
  view, including the lock: free means unlocked. Every choice's clause
  carries over.
- **Pending transfers.** Which offers appear and disappear, per body, with
  fresh ids. This extends `OffersFrom` in `body_spec`.
- **Positivity.** For `burn` and `instruct` (`amount ≤ free`), every active
  token's amount is positive. This follows from `ensure` on every create; it
  is the first invariant beyond unique ids.

The abstraction is checked on the transfer scenario in
`tests/SpliceLeanTests/Stage1.lean`, section "The escrow abstraction".

**What was built** (2026-11-15):

| Piece | Where | Non-blank lines |
|---|---|---|
| Exact lookup equations for `add`/`remove`, `lookup_of_mem`, `exec1_create_ensure` (generic) | `LedgerLemmas.lean` | ~75 |
| The input loop's lemmas for any weight that counts unlocked holdings (`CountsUnlocked`); the old lemmas became corollaries | `Bodies.lean` | ~+30 |
| Abstraction lemmas (`free_add`, `pending_add`, ...), `free_nonneg` | `Escrow.lean` | ~90 |
| Frame lemmas: the input loop keeps every offer and the id counter | `Escrow.lean` | ~70 |
| `step_escrow`: one commit is one step, and keeps the `ensure` invariant; by cases on command, template and choice | `Escrow.lean` | ~310 |
| `reachable_ens`, `refines` | `Escrow.lean` | ~15 |

For comparison: `body_spec` with its helpers is ~350 lines, and `ownership`,
`total_supply` and `offer_consent` are 100–130 lines each, statements and
helpers included.

**Observations.**
- **Nothing in it was hard.** Each case was mechanical. The work was in
  bookkeeping: exact equations for the abstract state, field by field.
- **The cost is repetition.** `step_escrow` destructures each choice body a
  third time (after `body_spec` and the weight lemmas). The planned
  "lift the skeleton into `Ledger`" and a generic "created minus consumed"
  lemma would remove most of it. With them, a choice would be specified once,
  as the contracts it creates and archives, and every property, this one
  included, would read from that.
- **It found one invariant the other properties did not need**: every active
  contract satisfies its `ensure` (`reachable_ens`), so free balances are
  never negative. Supply and ownership are equations and never needed it.
- **Not yet derived from it:** the corollaries listed above (consent,
  exactness, once, no overdraft). Each is an induction over abstract runs,
  independent of the token code.

## A corollary: settled at most once (agreed, proved, pinned 2026-11-15)

To see what the model buys, one corollary was derived (maintainer: "Let's
derive one corollary"). It is the property asked about earlier, generalised
to every outcome:

```lean
def Settles (ch : Choice) : Prop :=
  ch = .TransferInstruction_Accept ∨ ch = .TransferInstruction_Reject ∨
    ch = .TransferInstruction_Withdraw

theorem settle_once
    (hs : Reachable TestToken Choice s₀)
    (h₁ : applyCommit s₀ c₁ = .ok (s₁, tx₁)) (hc₁ : c₁.cmd = .exercise cid ch₁) (hch₁ : Settles ch₁)
    (hf : Follows TestToken Choice s₁ s₂)
    (h₂ : applyCommit s₂ c₂ = .ok (s₃, tx₂)) (hc₂ : c₂.cmd = .exercise cid ch₂)
    (hch₂ : Settles ch₂) : False
```

In words: once a commit has accepted, rejected or withdrawn the offer `cid`,
no later commit can accept, reject or withdraw it again, whatever happens in
between. `Follows` (new, in `Ledger.lean`) is "reached by zero or more valid
commits". Axioms: `[propext, Classical.choice, Quot.sound]`. Pinned.

**How it uses the model** (~110 lines in all):

| Part | Looks at | Lines |
|---|---|---|
| `Step.nextId_le`, `Step.pending_new`, `Step.settled`: in the escrow spec, a settled id stays settled | the spec only | ~40 |
| `follows_settled`: so across any commits, via `refines` | the spec only | ~15 |
| `settle_run`: a settling commit needs a pending offer and leaves its id settled | the code (three choices) | ~30 |
| `settle_once` | | ~15 |

The commits *between* the two settlements are handled entirely in the spec:
40 lines about nine abstract steps, with no choice bodies and no Daml. Without
the model, that part would be an induction over arbitrary commits through
every choice body: a fourth destructuring of the code, plus the fresh-id
reasoning. Only the two endpoints, which are about specific choices, read the
code. That is the pattern the model makes cheap: properties about *what can
happen in between* are proved once, at the level of nine steps.
