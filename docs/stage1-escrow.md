# Stage 1: transfers refine an escrow spec (PROPOSAL, awaiting review)

Proposed 2026-11-15. The Lean is in
[`SpliceLean/Stage1/Escrow.lean`](../SpliceLean/Stage1/Escrow.lean); the
theorem is stated with `sorry -- pending property`. Nothing is pinned or
proved yet.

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

## Expected proof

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
