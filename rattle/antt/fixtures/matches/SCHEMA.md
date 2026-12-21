# What a refusal's `meta.json` holds

*Written by hand, off the rules' 18.3, before the compiler existed: what each field of a refusal's data MUST hold, as plain data that a test can compare. `crates/antt/tests/matches_terms.rs` holds `kind` and `code` today; the fields are not compared yet.*

One folder for each refused text: `R.<row>-<short-name>/` for a row of 21.2, `R.18.3-<Variant>-<short-name>/` for a variant of 18.3 that no row reaches; `….remedy/` beside it holds the remedied text.

- `verdict`: `refused`, `admitted`, `could not tell` (a limit, 18.1), `skipped` (18.6) or `admitted with holes`.
- `row`: the number in 21.2, if the text has one.
- `refusal.variant`: the variant of 18.3, or null where the refusal is the elaborator's own and no variant (18.3: "passes through"; then `passes_through` says what).
- `refusal.kind`, `refusal.code`: the printed kind, and the code of the refusal's data (`docs/elaborator/messages-as-data.md`); `code` is null where the refusal has none. `refusal.told_by`: where the elaborator refuses the text before the compiler of matches is asked, so that the code is the elaborator's.
- `refusal.at`: for `Stuck`, the `at` of 18.3. `Stays(<step>)` names the step.
- `refusal.rule`, `refusal.premise`: the rule, and the premise in the rule's words.
- `refusal.fields`: what each field must hold.

## The fields

- **An argument:** `{"name", "position"}`, its author's name (null if the signature gives none) and its place in the signature, counted from 1, implicit binders included, and not counting a module's parameters.
- **A field of a constructor:** `{"name", "field_of", "field_position"}`.
- **`equation`:** `T`, `u` (the scrutinee's side), `v` (the target's side), as the author would write them at the state where the equation is in hand; `index_position`, counted from 1; `path`: the place, `[k, "c.i", …]`, `".0"` for a record's field; `place_holds`: what the place holds as declared, and whether it is bare.
- **`case`:** the constructor of the case. **`split.variable`:** the variable split, null in a local `elim`.
- **`arose`:** `{"kind": "split" | "local elim" | "opening" | "the statement of a clause"}`. A local `elim` adds `named`, each variable with `of_gamma_plus`. An opening adds `component` and `item`, 8.2's item that said no. A statement adds the clause, the place of the pattern in hand, and the binders named with place and `live`.
- **`w`, `f`:** the solved variable, with `side` (`target` or `scrutinee`) and `component` where it is one.
- **`not_before`:** section 6's `NotBefore`: `asked` (Type or Value), `value`, `type`, `w`, `first`, `rule`. `first` is sought in the second run (18.2), for the words only.
- **`heads`:** `NoStep`'s `HeadKind`s: `T`, `u`, `v`. **`near`:** the word of 18.3, or null.
- **`side`, `could_be`, `part`:** `ASideMayBecomeAVariable`'s (7.2b): which side is not shut (`target` or `scrutinee`; the target's is asked first); a variable of the match that no part of that side rules out, the first if there are several; the first part of the side that an instance can change, or null.
- **`places`:** `NotStructural`'s reading of the call, one for each variable of the root's Δ and each field on the path: `descends`, `repeats` or `neither`.
- **`remedy.argument_to_move`:** the argument, or null. `alternatives` where 14.4 offers more than one.

`doubt` says where the writer was unsure.
