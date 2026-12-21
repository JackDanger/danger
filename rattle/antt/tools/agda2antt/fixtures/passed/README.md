# fixtures/passed: helpers that call the function they belong to

A small Agda development, all but `UnderAField` and `AbsurdPlace` written to make `src/passed.rs` emit text that AnTT accepts and that means something else.
The functions under test are followed by equations proved by `refl` whose right-hand sides are the values Agda 2.8.0 computed (81 of them), chosen so that a value changes if two variables of one type, two calls, two cases or two arguments are exchanged.
They do not see everything: replacing the right-hand side of each of the library's clauses in turn found 22 of 201 that no equation observes, five of them helpers' `zero` clauses that hold passed calls (`f1`, `f2`, `g4`, `g6`, `k1`).
AnTT's fixture gate re-checks them on the emitted library, `fixtures/surface/libraries/agda2antt-passed`.

`Pre` has the data types and the small functions the others use; `Base` is the other fixtures' `Base`.

- `OneType`: where-helpers with several variables of ONE type, in an order other than the parent's arguments; a place that the parent matches on.
- `ThreeDeep`: a helper of a helper of a helper, each calling the parent, so that a call is passed on twice.
- `WithFields`: a `with` on a value whose constructors have several fields of one type; nested ones whose inner matched value mentions the outer pattern's variables; `with` and `where` under one clause.
- `NamedRec`: top-level functions called `rec`, `rec1`, `e`, `k`, of the very types of what is passed in: the new arguments and the bound names must not capture them.
- `NamesACall`: helpers that only name a call, with their arguments in another order, used twice, under a λ, and in each other.
- `HeadLambdas`: clauses of different lengths, λs at the head of a body, more arguments at a mention than the helper's clauses bind, a λ with a call handed to a variable.
- `FieldOfACall`, `FieldsNested`: parents defined by copatterns whose helpers name fields of calls, `(c1 y x l).la`, with same-typed arguments permuted; more copatterns after the field.
- `FieldInAType`: a helper whose TYPE names an earlier field of the record under construction and checks only because that field computes (the shape of the cubical library's `pushoutToSquare`).
- `InALemma`: a lemma about a function whose helpers were rewritten, and a `with` in the lemma.
- `AbsurdPlace`: a helper's call has a variable that the helper binds itself at a place that the parent matches on ONLY by an absurd pattern, while the recursion goes down on another argument (a bounded search has the shape: `any-elim zero p ()`, and `pick (inl e') = … any-elim m p e'`).
  `a1`: the place is the last one. `a2`: another argument of the call differs from the clause's too. `a3`: an argument of the clause's own stands after the place.
- `UnderAField`: a λ with a call, handed to a FIELD (a proof has the shape: `lemma f g .snd (λ x h y k c → … rec …)`). Agda leaves the record type's parameters out of a field's arguments, so the λ's type, which gives the types of the variables that the call is abstracted over, is read off the type of what the field is taken of.
  `u1`, `u2`: the field of a lemma's result. `u3`: a field of a field, and of an argument of the helper.
  `u4`: the call is abstracted over a variable of the λ whose type mentions an earlier one.
  `u5`: the record's type mentions an earlier argument of the helper.
  `u6`: the helper matches first, so the calls are abstracted over what it binds from there on.
  `u7` to `u10`: groups that come out whole without reading anything off, because the variable is itself an argument of the call and gets the type that the function declares for that argument. They are left as they were. What could be read off is poorer: a type with a parameter that Agda left out (`u7`, `u8`), a type that mentions a variable without a type, a type that brings one more variable into the call.

*Controls* (before `UnderAField` was added): with the substitution reversed, or its first two entries exchanged, where a helper's mentions are completed (`complete` in `pass_in`), AnTT refuses 76 and 28 of the library's then 176 declarations; the same two faults where a `with` is matched in its clause (`match_in_place`), 17 and 6.
The last six are all equations that no longer hold.
With the converter as it was before `UnderAField` was added, `u1` to `u6` are holes (13 `-- HOLE` lines, 25 of the module's declarations not admitted). With the reading-off always on, `u7`, `u8` and `u9` are holes (12 declarations not admitted). With the two tries in the other order, `u10`'s call is abstracted over one more variable, and the test fails.

`fixtures/redump.sh WORK passed` makes the dumps again (Agda 2.8.0).
