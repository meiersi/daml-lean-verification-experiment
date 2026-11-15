import SpliceLean

/-!
# Statement and axiom pins

The maintainer reviews every property statement and every definition it
depends on. This file pins what was reviewed, so that any change to it shows
up as an explicit diff in a commit.

For each reviewed property `P`:

* `#check @P` and `#print` of each definition it depends on, under
  `#guard_msgs`: the statement pin;
* `#print axioms P` under `#guard_msgs`: the axiom pin. A proved property
  shows at most `[propext, Classical.choice, Quot.sound]`. A stated but not
  yet proved property also shows `sorryAx`.

Update a pin only together with the maintainer's agreement, recorded in
`JOURNAL.md`.

No property has been stated yet.
-/
