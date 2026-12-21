# With-functions that call their function back: matched in the clause, or given the calls, and one that stays a hole

`agda/WithNamedType.agda` has five functions with a `with` whose branches call the function back, so that the function Agda makes for the `with` (`with-N`) is in one reference cycle with it.
Where the with-clauses only match the one value, the converter writes the match in the clause, `elim e [ … ]`, and the with-function is gone; otherwise it makes the calls in the function's own clause and passes them to the with-function, which it prints at the top level (`src/passed.rs`; the README's "Agda lifts a clause's `where` helpers").
It reads no type of the with-function's leading arguments, which Agda writes normalized after the matched value (the slips module `WithNormalized` has that shape from source; `fixtures/slips/README.md`).

- `pick` is a function of a section whose parameter `s` is typed through a one-clause name, `Same k` (a copy made by a module application).
  Its `with` is matched in the clause.
  The unit test `a_with_function_s_calls_are_passed_to_it_or_its_hole_says_why` in `src/main.rs` reads the dump twice, as it is and with `Same k` replaced by `k ≡ k` in `with-44`'s type by hand: whole both times.
- `reach` has a with-branch that matches `refl` and so determines a variable of the parent's clause, `n`.
  `src/withs.rs` puts `n` after the clause's other variables, and the calls are stated over those: `with-108 l r i rec1 rec2 _ (same refl) = rec2 i`.
  The slips module `WithDetermines` has the shapes with values.
- `nestp` has a `with` nested in a with-clause of such a function; `nestq` has a nested `with` whose INNER with-clauses match on a variable of the function's own clause (`b`).
  In `nestp` a call in the inner function is passed to it by the outer one, which gets it from the parent's clause; in `nestq` the outer `with` is matched in the clause and the inner function gets its calls in a case of that match.
  Both come out whole; AnTT admits them.
- `deep` has with-clauses that match on the RECURSIVE FIELD `l` of the parent's clause, and calls `deep` on a part of it.
  The call has a variable that the with-function binds itself at the place that `deep` matches on, so it is no call on a part of the parent clause's pattern.
  It stays a group of holes, and the hole must say so: "a call in WithNamedType.with-140 has the variable 'x', which WithNamedType.with-140 binds itself, as argument 1 of WithNamedType.deep, which matches on that argument: …".

It is not part of a fixture library; `fixtures/redump.sh` makes the dump again (Agda 2.8.0).
