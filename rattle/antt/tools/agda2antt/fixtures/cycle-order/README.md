# fixtures/cycle-order: a helper whose type names a sibling that names a recursive call

One Agda module, written for this purpose, and its dumps made BY NEED (`agda2antt dump --own --closure`).

`CycleOrder.go` and its three where-helpers are one reference cycle in the dump.
`mid = go f n` only names a recursive call, `typed : mid ≡ mid` has it in its TYPE, and `step = pick mid typed` uses both.

The converter once kept the four as holes, each printed as its signature and `= ?`, and the fixture was about their order: AnTT reads a file from the top, so `mid` had to be declared before `typed`, and a dump made by need lists the definitions in the order the walk met them, here `typed` before `mid`.
That placing is still what a cycle kept as holes gets (`ordered_units` in `src/emit/mod.rs`); `a_cycle_s_members_are_placed_names_before_uses` there pins it, with the case where the needs go round.

Now the call is made in `go`'s clause and passed in (`src/passed.rs`): `mid` is gone, `typed : (f : ℕ) → (n : ℕ) → (rec : ℕ) → rec ≡ rec` states its type of the argument, and `go (suc (suc f)) n = step f n (go f n)`.
AnTT admits the module (run by hand; the fixture is in no library that the gate checks).

The test `a_helper_s_type_that_names_a_call_is_stated_of_the_argument` (`src/main.rs`) checks that the dump still has `typed` before `mid`, emits it, and reads those lines in that order.

`agda/Base.agda` is the other fixtures' `Base`; the by-need dump of it holds only what `CycleOrder` uses.

`fixtures/redump.sh` makes the dumps again (Agda 2.8.0), from the one root `CycleOrder` with `dump --own --closure`; it keeps the `(seeds …)` lines too.
