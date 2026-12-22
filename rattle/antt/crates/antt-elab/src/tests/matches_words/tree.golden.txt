The words of a match's refusals, on samples built by hand: crates/antt-elab/src/tests/matches_words/tree.rs; matches_words.rs beside that folder says how to renew this file.

match-clauses-differ-in-their-number-of-patterns: the clauses differ
  the clauses have different numbers of patterns (1, 2)
  WRITE: write the same number in every clause; a constructor with arguments is one pattern, in parentheses, `f (suc n)`

pattern-at-no-function-type: the declared type is too short
  the clauses write 3 patterns, and the declared type has only 2 explicit arguments: after that it is `ℕ`
  WRITE: write 2 patterns in each clause and bind the rest in the body by `λ`, or give the type more arguments

pattern-at-no-function-type: the declared type is too short, and what is left of it is only sealed
  the clauses write 3 patterns, and the declared type has only 2 explicit arguments: after that it is `ℕ` — to compute this type further antt would have to unfold `Nat`, which does not unfold here: if the body needs it, name it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)
  WRITE: write 2 patterns in each clause and bind the rest in the body by `λ`, or give the type more arguments

pattern-at-no-function-type: the declared type has one argument
  the clauses write 2 patterns, and the declared type has only 1 explicit argument: after that it is `ℕ`
  WRITE: write 1 pattern in each clause and bind the rest in the body by `λ`, or give the type more arguments

clause-binds-too-few-dimensions: some of a square's dimensions
  each clause writes 1 of the 2 dimension patterns, but an extension type's elements bind all its dimensions at once; the signature from the first of them on is the 2-dimensional extension type `ℕ → ℕ`
  WRITE: write all 2 dimension patterns, or none and bind the dimensions on the right (with two dimensions, `… = λ i j. …`)

match-not-exact-split: within an argument's pattern
  no argument can be matched first here: at field 2 of `cons` in component 1 of the tuple at argument 1 clause 1 has a constructor and clause 2 has a tuple or a record's pattern: no type is matched by both (a constructor matches a data type, the others a record type) — in the case `f a (suc n)`
  WRITE: write the kind of pattern that the type at field 2 of `cons` in component 1 of the tuple at argument 1 takes, in clause 1 or in clause 2

match-not-exact-split: at an implicit field
  no argument can be matched first here: at the implicit field `n` of `cons` at argument 2 clause 1 has a constructor and clause 2 has a tuple or a record's pattern: no type is matched by both (a constructor matches a data type, the others a record type) — in the case `f a (suc n)`
  WRITE: write the kind of pattern that the type at the implicit field `n` of `cons` at argument 2 takes, in clause 1 or in clause 2

match-not-exact-split: a constructor in one clause and a tuple pattern in another
  no argument can be matched first here: at argument 1 clause 1 has a constructor and clause 2 has a tuple or a record's pattern: no type is matched by both (a constructor matches a data type, the others a record type) — in the case `f a (suc n)`
  WRITE: write the kind of pattern that the type at argument 1 takes, in clause 1 or in clause 2

match-not-exact-split: several clauses and one
  no argument can be matched first here: at argument 1 clauses 1, 3 have a constructor and clause 2 has a tuple or a record's pattern: no type is matched by both (a constructor matches a data type, the others a record type) — in the case `f a (suc n)`
  WRITE: write the kind of pattern that the type at argument 1 takes, in clauses 1, 3 or in clause 2

match-name-bound-twice
  `x` is bound 2 times on this left-hand side
  WRITE: give each occurrence a name of its own, or write `_` where the value is decided by the others

match-hypothesis-named-in-a-clause
  a clause of a function cannot name an induction hypothesis: `(r → h)` is for a case of an `elim` expression
  WRITE: write the field's pattern alone, and call the function on it in the body

match-hypothesis-on-a-nested-pattern
  `h` names the hypothesis of a field of a nested pattern: a hypothesis can be named only on a field of the case's own constructor
  WRITE: match the inner value by an `elim` of its own, or write the function by clauses

match-overlap: a label with every form of a place
  clauses 2, 3 all match `f {n = suc m} (cons x (cons y ys)) (p , q) i _`: the first takes it, so the others can never apply
  WRITE: take out all but one, or put the narrower patterns first

match-overlap: the cases of an elim expression
  cases 1, 2 all match `suc n`: the first takes it, so the others can never apply
  WRITE: take out all but one, or put the narrower patterns first

match-overlap: a name that may be meant for a constructor
  clauses 1, 2 all match `f a (suc n)`: the first takes it, so the others can never apply
  WRITE: `zero` names no constructor here, so it is a variable and matches every value; for the constructor write `ℕ.zero`

match-clause-covers-nothing: a clause
  clause 3 can never apply: those above it take every value that it matches
  WRITE: take clause 3 out

match-clause-covers-nothing: a case of an elim expression
  case 3 can never apply: those above it take every value that it matches
  WRITE: take case 3 out

match-wrong-constructor: no candidate: the name's data type was not admitted
  this pattern's name stands for no constructor that is admitted, and so for none of `ℕ`, the type that is matched on here
  WRITE: write one of its constructors (`zero`, `suc`), a variable or `_`

match-wrong-constructor: one candidate
  this pattern's constructor `true` is no constructor of `ℕ`, the type that is matched on here: it belongs to `Bool`
  WRITE: write one of its constructors (`zero`, `suc`), a variable or `_`

match-wrong-constructor: several candidates; more constructors than are told
  none of `A.c`, `B.c`, which this pattern's name may stand for, is a constructor of `D`, the type that is matched on here (`T b`): they belong to `A` / `B`
  WRITE: write one of its constructors (`c1`, `c2`, `c3`, `c4`, `c5`, `c6`, `c7`, `c8`, …), a variable or `_`

match-wrong-constructor: it belongs to another data type that is spelled alike
  this pattern's constructor `yes` is no constructor of `Dec`, the type that is matched on here (`T b`): it belongs to `Dec`, a DIFFERENT data type that is spelled alike (the prelude's, or another module's): the constructor that is in scope under this name is that one's
  WRITE: write one of its constructors (`yes`, `no`), a variable or `_`

match-wrong-constructor: the quoted type names a variable that the text writes further out, and a nearer binder hides
  this pattern's constructor `true` is no constructor of `T`, the type that is matched on here (`T b`): it belongs to `Bool` — `b'` is not in scope here, so what is shown does not paste back as it stands: it is the variable that the text writes `b` further out, and a nearer `b` hides it; once the nearer one has another name, it can be written
  WRITE: write one of its constructors (`c`), a variable or `_`

match-wrong-constructor: the quoted type names a variable that the text writes elsewhere; no nearer binder was found (a value made by hand: no text is known)
  this pattern's constructor `true` is no constructor of `T`, the type that is matched on here (`T b`): it belongs to `Bool` — `b'` is not in scope here, so what is shown does not paste back as it stands: it is a variable that the text writes `b` elsewhere, and it cannot be named here
  WRITE: write one of its constructors (`c`), a variable or `_`

match-wrong-constructor: a type with no constructor
  this pattern's constructor `true` is no constructor of `Empty`, the type that is matched on here: it belongs to `Bool`
  WRITE: write a variable or `_`: the type has no constructor

match-constructor-of-two-types
  this case's name stands for a constructor of `Forest` and for one of `Tree`, and this `elim` has cases for both types
  WRITE: write the one that is meant, `Forest.nil` or `Tree.leaf`

match-constructor-arity: no field
  `zero` has no explicit field, and this pattern writes 1
  WRITE: write `zero` alone

match-constructor-arity: one field
  `suc` has one explicit field, and this pattern writes 2
  WRITE: write one pattern after `suc`

match-constructor-arity: several fields
  `cons` has 2 explicit fields, and this pattern writes 1
  WRITE: write 2 patterns after `cons`

match-constructor-arity: a path constructor: fields and dimensions
  `squash` has 2 explicit fields and one dimension, and this pattern writes 2
  WRITE: write 3 patterns after `squash`

match-no-such-implicit-field: it has implicit fields
  `cons` has no implicit field called `z`
  WRITE: name one of its implicit fields: `A`, `n`

match-no-such-implicit-field: it has none
  `suc` has no implicit field called `z`: it has no implicit field at all
  WRITE: take the pattern for `z` out

implicit-named-again: an implicit field of a constructor is named again
  `{n = …}`: a pattern before this one already names `cons`'s implicit `{n}`, and `cons` has no further `{n}`; remove this pattern, or write it in place of the earlier one

match-implicit-field-named-out-of-order: too late
  `{n = …}` is written too late: constructor `cons`'s implicit `{n}` comes earlier in its type than the patterns before this one reach (implicit arguments are matched by name in the type's order)
  WRITE: move `{n = …}` left

match-implicit-field-named-out-of-order: too early
  constructor `cons` has no implicit argument `{n}` before its next explicit argument (implicit arguments are matched by name in the type's order)
  WRITE: move `{n = …}` right, behind the patterns for the explicit arguments that come before it in the type of `cons`

match-implicit-field-named-out-of-order: an instance field
  constructor `cons` has no implicit argument `⦃-o⦄` before its next explicit argument (implicit arguments are matched by name in the type's order)
  WRITE: move `⦃-o = …⦄` right, behind the patterns for the explicit arguments that come before it in the type of `cons`

match-implicit-field-named-out-of-order: a brace is kept from a dash at the name's beginning
  `{ -n = …}` is written too late: constructor `cons`'s implicit `{ -n}` comes earlier in its type than the patterns before this one reach (implicit arguments are matched by name in the type's order)
  WRITE: move `{ -n = …}` left

match-implicit-field-named-out-of-order: and at its end
  `{n- = …}` is written too late: constructor `cons`'s implicit `{n- }` comes earlier in its type than the patterns before this one reach (implicit arguments are matched by name in the type's order)
  WRITE: move `{n- = …}` left

match-implicit-field-named-out-of-order: and from a `!` at its beginning
  constructor `cons` has no implicit argument `{ !n}` before its next explicit argument (implicit arguments are matched by name in the type's order)
  WRITE: move `{ !n = …}` right, behind the patterns for the explicit arguments that come before it in the type of `cons`

match-implicit-field-named-out-of-order: and at its end
  constructor `cons` has no implicit argument `{n! }` before its next explicit argument (implicit arguments are matched by name in the type's order)
  WRITE: move `{n! = …}` right, behind the patterns for the explicit arguments that come before it in the type of `cons`

match-hypothesis-of-no-recursive-field
  `h` names the hypothesis of `x`, which is no recursive field: its type does not end in the type that is matched on
  WRITE: write the field's pattern alone

match-missing-case: by clauses
  no clause covers the case `f a (suc n)`, and its index equations do not rule it out (antt does not search its arguments for one of an empty type)
  WRITE: write the clause `f a (suc n) = …`, or, if an argument `y` of that case has an empty type, name `y` and write `f a (suc n) = elim y [ ]`

match-missing-case: by clauses: an operator, an operator's constructor in its hole and as an argument, a name that is a part of an operator's
  no clause covers the case `(x ∷ suc (y ∷ ys)) ≤? (x) _`, and its index equations do not rule it out (antt does not search its arguments for one of an empty type)
  WRITE: write the clause `(x ∷ suc (y ∷ ys)) ≤? (x) _ = …`, or, if an argument `y` of that case has an empty type, name `y` and write `(x ∷ suc (y ∷ ys)) ≤? (x) _ = elim y [ ]`

match-missing-case: by clauses: an implicit argument whose name begins with a dash, so that an operator stands by prefix
  no clause covers the case `◌+◌ { -n = suc _} a b`, and its index equations do not rule it out (antt does not search its arguments for one of an empty type)
  WRITE: write the clause `◌+◌ { -n = suc _} a b = …`, or, if an argument `y` of that case has an empty type, name `y` and write `◌+◌ { -n = suc _} a b = elim y [ ]`

match-missing-case: by clauses, sought: an argument's type is empty there
  no clause covers the case `f a (suc n)`: no constructor fits the type of `a` there, but antt does not search a case's arguments for one of an empty type
  WRITE: write the clause `f a (suc n) = elim a [ ]`

match-missing-case: by clauses, sought: no argument's type is
  no clause covers the case `f a (suc n)`, and its index equations do not rule it out
  WRITE: write the clause `f a (suc n) = …`

match-missing-case: by clauses, sought: the file cannot write the case's constructor
  no clause covers the case `f ‹out of reach home.A.v1›`, and its index equations do not rule it out — a line with `‹out of reach …›` does not paste: antt found no way to write that constructor here, but a last case or clause with `_` there takes it
  WRITE: write the clause `f ‹out of reach home.A.v1› = …`

match-missing-case: by clauses, sought: several cases
  no clause covers 2 cases, and their index equations do not rule them out (antt does not search a case's arguments for one of an empty type)
  WRITE: write the clauses:
  f a (suc n) = elim a [ ]
  f a zero = …

match-missing-case: in an elim expression, sought: several cases
  no case of the `elim` covers 2 cases, and their index equations do not rule them out
  WRITE: write the cases:
  suc n ↦ …
  zero ↦ …

match-elim-with-no-cases-is-missing-a-case: by clauses, at an absurd clause
  this `elim … [ ]` claims that no constructor fits, and the case `f a (suc n)` is not ruled out by its index equations
  WRITE: write the clause `f a (suc n) = …`

match-elim-with-no-cases-is-missing-a-case: by clauses, at an absurd clause, sought: several constructors fit
  this `elim … [ ]` claims that no constructor fits, and 2 cases are not ruled out by their index equations
  WRITE: write the clauses:
  f a (suc n) = …
  f a zero = …

match-elim-with-no-cases-is-missing-a-case: in an elim expression with no case, sought: one constructor fits
  this `elim … [ ]` claims that no constructor fits, and the case `suc n` is not ruled out by its index equations
  WRITE: write the case `suc n ↦ …`

match-missing-case: in an elim expression
  no case of the `elim` covers `suc n`, and its index equations do not rule it out (antt does not search its arguments for one of an empty type)
  WRITE: write the case `suc n ↦ …`, or, if an argument `y` of that case has an empty type, name `y` and write `elim y [ ]` for the case's value

match-elim-with-no-cases-is-missing-a-case: in an elim expression with no case
  this `elim … [ ]` claims that no constructor fits, and the case `suc n` is not ruled out by its index equations
  WRITE: write the case `suc n ↦ …`

match-no-case-for-a-constructor-under-a-written-motive
  an `elim … as` has a case for every constructor of `ℕ`, and none is written for `zero`, `suc`: with a written motive no case is ruled out by its indices
  WRITE: write the cases:
  zero ↦ …
  suc n ↦ …

match-no-case-for-a-constructor-under-a-written-motive: one case
  an `elim … as` has a case for every constructor of `ℕ`, and none is written for `suc`: with a written motive no case is ruled out by its indices
  WRITE: write the case `suc _ ↦ …`

match-no-case-for-a-constructor-under-a-written-motive: a constructor of another type of the block
  an `elim … as` with a motive for each type has a case for every constructor of the `mutual` block of `Tree`, and none is written for `nil`: with a written motive no case is ruled out by its indices
  WRITE: write the case `nil ↦ …`

match-unreachable-clause: an equation rules the case out
  clause 2 can never apply: its case `f a (suc n)` is ruled out by the index equation `suc m` = `n` (at type `ℕ`)
  WRITE: take clause 2 out

match-unreachable-clause: a case of an elim expression
  case 1 can never apply: `suc n` is ruled out by the index equation `suc m` = `n` (at type `ℕ`)
  WRITE: take case 1 out

match-unreachable-clause: refuted, and by which equation is not known
  clause 2 can never apply: its case `f a (suc n)` is ruled out by its index equations
  WRITE: take clause 2 out

match-unreachable-clause: the indices had decided another value
  clause 2 can never apply: where its pattern has a constructor, the indices have already decided another value (`g a`)
  WRITE: take clause 2 out

match-on-no-data-type: a function type
  a match on constructors stands here, and the type of what it matches on, `ℕ → ℕ`, is a function type
  WRITE: write a variable or `_` here

match-on-no-data-type: a cubical subtype
  a match on constructors stands here, and the type of what it matches on, `ℕ`, is a cubical subtype
  WRITE: write a variable or `_` here; a body that is nothing but `elim y [ ]` counts as such a match: write it under a `let`, as in `let z = … in elim y [ ]`

match-on-no-data-type: a record type
  a match on constructors stands here, and the type of what it matches on, `ℕ × ℕ`, is a record type
  WRITE: write a tuple or a record's pattern, a variable or `_` here

match-on-no-data-type: a type that does not compute
  a match on constructors stands here, and the type of what it matches on, `T b`, is stuck: it does not compute to a type former here (a type that does not compute yet is not waited for)
  WRITE: match first on the argument from which the type computes: declare it earlier, or match on it in one function and do the present match in a helper

match-on-no-data-type: a type that is only sealed
  a match on constructors stands here, and the type of what it matches on, `T b`, is stuck: it does not compute to a type former here — to compute this type further antt would have to unfold `Nat`, which does not unfold here: if the body needs it, name it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)

match-tuple-pattern-at-no-record: a data type
  a tuple pattern stands here, and the type of what it matches, `ℕ`, is a data type
  WRITE: write a constructor pattern, a variable or `_` here

match-tuple-pattern-at-no-record: a type that does not compute
  a tuple pattern stands here, and the type of what it matches, `T b`, is stuck: it does not compute to a type former here (a type that does not compute yet is not waited for)
  WRITE: match first on the argument from which the type computes: declare it earlier, or match on it in one function and do the present match in a helper

match-tuple-pattern-at-no-record: a type that is only sealed
  a tuple pattern stands here, and the type of what it matches, `T b`, is stuck: it does not compute to a type former here — to compute this type further antt would have to unfold `Nat`, which does not unfold here: if the body needs it, name it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)

match-tuple-pattern-at-no-record: a universe
  a tuple pattern stands here, and the type of what it matches, `ℕ`, is a universe
  WRITE: write a variable or `_` here

match-records-pattern-at-no-record
  a record's pattern stands here, and the type of what it matches, `ℕ`, is a data type
  WRITE: write a constructor pattern, a variable or `_` here

match-goal-is-a-pretype
  a match cannot have the result type `ℕ → ℕ`: it is a pretype (a cubical subtype, a function from a face, 𝕀 or 𝔽), and an eliminator's motive must land in a universe
  WRITE: take the arguments up to a Kan type as patterns, or name what is matched and take it apart in the body

match-goal-is-no-function
  `elim [ … ]` is a function, and the type that is expected here, `ℕ`, is a data type
  WRITE: to match on a value `e`, write `elim e [ … ]`

match-goal-is-no-function: a type that is only sealed
  `elim [ … ]` is a function, and the type that is expected here, `T b`, is stuck: it does not compute to a type former here — to compute this type further antt would have to unfold `Nat`, which does not unfold here: if the body needs it, name it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)

match-goal-has-no-argument-to-match-on: a function type with no explicit argument to match on
  `elim [ … ]` matches on the first explicit argument of the type that is expected here, `ℕ → ℕ`, which has none: after its implicit arguments it is `ℕ`, a data type
  WRITE: to match on a value `e`, write `elim e [ … ]`

match-goal-has-no-argument-to-match-on: its first explicit argument is a dimension
  `elim [ … ]` matches on the first explicit argument of the type that is expected here, `ℕ → ℕ`, and that argument is a dimension, at which no constructor can be matched
  WRITE: to match on a value `e`, write `elim e [ … ]`

match-goal-has-no-argument-to-match-on: its first explicit argument's type is no data type
  `elim [ … ]` matches on the first explicit argument of the type that is expected here, `ℕ → ℕ`, and that argument's type, `ℕ × ℕ`, is a record type
  WRITE: to match on a value `e`, write `elim e [ … ]`

match-constructor-pattern-at-a-decided-value
  a constructor pattern stands where the indices have already decided the value `g a`, which has no constructor at its head
  WRITE: write `_` or a variable here, and match on the argument that the value came from

tuple-pattern-of-another-length
  this tuple pattern has 3 components, but `ℕ × ℕ` has 2
  WRITE: write a tuple pattern of 2 components

match-clause-does-not-hold-by-computation
  clause 2 does not hold by computation of the function that was compiled from the clauses: its two sides are `suc m` and `m` (at type `ℕ`)

match-needs-derived-definitions-that-were-not-admitted
  this match needs a definition that antt derives from the declaration of `D`, and those were not admitted, so this cannot be checked
  WRITE: mend first what is told at the declaration of `D`
