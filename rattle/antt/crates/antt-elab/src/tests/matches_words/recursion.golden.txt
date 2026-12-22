The words of a match's refusals, on samples built by hand: crates/antt-elab/src/tests/matches_words/recursion.rs; matches_words.rs beside that folder says how to renew this file.

match-not-structural: nothing was passed over
  the call `f a (g n)` is not structural: at no argument is what it passes a proper part of that argument's own pattern (antt reads the text of the call against the patterns; a blank argument counts as what unification forces, any other blank as the pattern again)
  WRITE: write the pattern's own variable at the argument that gets smaller; if only a size gets smaller, match on an index or an added number that counts it, and pass the smaller number at the call

match-not-structural: the variable is an elim expression's
  the call `f a (g n)` is not structural: at no argument is what it passes a proper part of that argument's own pattern. It passes a variable that a case of an `elim` binds, and only the clause's own patterns count
  WRITE: write a clause for each case of the `elim`, with the case's pattern in place of the variable that the `elim` matches on: `f (suc n) = elim n [ … | suc m ↦ f m ]` becomes `f (suc (suc m)) = f m`

match-not-structural: the name stands alone
  the call `f` is not structural: the name stands here with no argument, so nothing gets smaller
  WRITE: write `f` with its arguments, in parentheses if the call is itself an argument: `(f …)`

match-not-structural: it gets smaller where another call does not
  the call `f (g a) n` gets smaller, but at no place where the recursion can go: at argument 2 the call `f a (g n)` neither gets smaller nor passes its clause's pattern again
  WRITE: change the call `f a (g n)` so that at argument 2 it passes a proper part of its clause's pattern, or that pattern again; if it gets smaller only at a field inside the pattern, recurse in a function that takes the field as an argument of its own

match-not-structural: it gets smaller, and no call was found in the way
  the call `f (g a) n` gets smaller, but at no place where the recursion can go: at argument 2 antt found no recursion that serves every call
  WRITE: make every recursive call pass, at argument 2, a proper part of its clause's pattern, or that pattern again

match-not-structural: two were passed over, each for its reason
  the call `f a (g n)` is not structural: at no argument is what it passes a proper part of that argument's own pattern (antt reads the text of the call against the patterns; a blank argument counts as what unification forces, any other blank as the pattern again); `y` is passed over, since its type does not compute to a data type there; `z` is passed over, since another argument is split first and its type has an index
  WRITE: write the pattern's own variable at the argument that gets smaller; if only a size gets smaller, match on an index or an added number that counts it, and pass the smaller number at the call

match-not-structural: a call of another function of the block
  the call `g (suc n)` is not structural: nothing that it passes is a proper part of a pattern of the clause in which it stands (antt reads the text of the call against the patterns, and no value)
  WRITE: pass `g`, at an argument on which it matches, a variable that a pattern of the clause binds at a recursive field

match-not-structural: a call of another function of the block; the variable is an elim expression's
  the call `g (suc n)` is not structural: nothing that it passes is a proper part of a pattern of the clause in which it stands. It passes a variable that a case of an `elim` binds, and only the clause's own patterns count
  WRITE: write the match by clauses, and pass `g`, at an argument on which it matches, a variable that a pattern of the clause binds at a recursive field

match-no-choice-of-arguments-serves-the-calls: a call of a function that never calls back
  `g` never calls `f`, directly or through another function, so the two need not share a `mutual` block. Inside one the call `g n zero` counts as recursive, and it does not get smaller as the block's recursion needs
  WRITE: declare `g` before the block

match-no-choice-of-arguments-serves-the-calls: one call: the function that is called writes no constructor where it gets smaller
  the call `g n zero` is not structural: it gets smaller only where the recursion cannot go. What it passes at argument 1 of `g` is a proper part of the pattern at argument 2 of `f`, but no clause of `g` writes a constructor at argument 1
  WRITE: match on argument 1 in the clauses of `g`, or pass the part of the pattern at an argument on which `g` matches

match-no-choice-of-arguments-serves-the-calls: one call: its own function cannot recurse where it gets smaller: a variable in some clause
  the call `g n` is not structural: it gets smaller only where the recursion cannot go. What it passes at argument 1 of `g` is a proper part of the pattern at argument 2 of `f`, but a recursion on argument 2 of `f` would have to be the function's first match, because the type has an index, and some clause writes no constructor there
  WRITE: write a constructor at argument 2 in every clause of `f`

match-no-choice-of-arguments-serves-the-calls: one call of the function itself, at two arguments: no data type; another is matched first
  the call `f a n` is not structural: it gets smaller only where the recursion cannot go. What it passes at argument 1 of `f` is a proper part of the pattern there, but the type of argument 1 of `f` is no data type. What it passes at argument 2 of `f` is a proper part of the pattern there, but a recursion on argument 2 of `f` would have to be the function's first match, because the type has an index, and every clause writes a constructor at an earlier argument too, which is matched first
  WRITE: write a variable at argument 1 in the clauses of `f`, and match on an argument whose type is a data type

match-no-choice-of-arguments-serves-the-calls: three calls: of the function itself, at either of two arguments; of another, by either of two pairs; one that gets smaller only where something bars it
  each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: `f a n` gets smaller at argument 1 or 2 of `f`; `g a n` passes, at argument 1 of `g`, a proper part of the pattern at argument 1 of `f`, or at argument 2 of `g`, a proper part of the pattern at argument 2 of `f`; `f (suc a) n` gets smaller at no argument on which `f` can recurse
  WRITE: change one of the calls `f a n`, `g a n`, `f (suc a) n`, or the patterns of its clause, so that all of them get smaller along one argument of each function

match-hypothesis-where-no-motive-is-written
  `h` names the induction hypothesis of `f`, a field of another type of the `mutual` block that is matched on here. Nothing is computed at that type here: no motive is written for it, so its motive is the constant `Unit`, and there is no hypothesis to use
  WRITE: write the recursion into the other type as another function of a `mutual` block, or give a motive for each type of the block and a case for each constructor of each: `elim e as P Q [ … ]`

match-call-too-deep-for-its-type: closed by a mutual block
  the call `f a m` descends 2 constructors deep, which `Tr` does not support, because the type is declared in a `mutual` block that has a path constructor
  WRITE: recurse one constructor at a time, through a helper function that does the inner match and stands in a `mutual` block with `f` (a `where` function cannot call it)

match-call-too-deep-for-its-type: closed by a path constructor
  the call `f a m` descends 3 constructors deep, which `S¹` does not support, because the type has a path constructor
  WRITE: recurse one constructor at a time, through a helper function

match-parameter-depends-on-what-the-recursion-generalizes: it hangs on another entry of the reach
  the recursion on `x` must generalize every argument from `a` on, since the call `f (suc a) n` passes something else at argument 1 (`a`), and parameter 1 of its type depends on `b`, which is one of them
  WRITE: declare `b` before `a`

match-parameter-depends-on-what-the-recursion-generalizes: it hangs on the first of the reach, which an index names
  the recursion on `x` must generalize every argument from `a` on, since index 1 of its type names that argument, and parameter 1 of its type depends on `a`, which is one of them
  WRITE: state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument after `x`

match-parameter-depends-on-what-the-recursion-generalizes: it hangs on the first of the reach, which a call changes
  the recursion on `x` must generalize every argument from `a` on, since the call `f (suc a) n` passes something else at argument 1 (`a`), and parameter 1 of its type depends on `a`, which is one of them
  WRITE: pass `a` unchanged at the call `f (suc a) n`: a recursion cannot change a parameter of the type that it goes by

match-parameter-depends-on-what-the-recursion-generalizes: it hangs on the first of the reach, in a block of functions
  the recursion on `x` must generalize every argument from `a` on, since in a block of functions that is all that stands before it, and parameter 1 of its type depends on `a`, which is one of them
  WRITE: declare `a` as a module's parameter, or take the function out of the block

match-parameter-depends-on-what-the-recursion-generalizes: what it hangs on has not been sought
  the recursion on `x` must generalize every argument from `a` on, since the call `f (suc a) n` passes something else at argument 1 (`a`), and parameter 1 of its type depends on one of them
  WRITE: declare what the parameter depends on before `a`

match-parameter-depends-on-what-the-recursion-generalizes: the call writes another text at a type with one element
  the recursion on `x` must generalize every argument from `a` on, since the call `f (record {}) n` passes something else at argument 1 (`a`), and parameter 1 of its type depends on `b`, which is one of them
  WRITE: in the call `f (record {}) n` pass `a` itself: its type has one element, so the call means the same

match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype: another entry than the first
  the recursion on `l` must generalize every argument from `a` on, since the call `f (suc a) n` passes something else at argument 1 (`a`), and `y` among them cannot be bound again (it stands at a pretype, or is a dimension that has a face or stands before such an argument)
  WRITE: declare `y` after `l`, or before `a`; and so every other argument among them that is a dimension or stands at a pretype

match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype: the call writes another text at a type with one element
  the recursion on `l` must generalize every argument from `a` on, since the call `f (record {}) n` passes something else at argument 1 (`a`), and `y` among them cannot be bound again (it stands at a pretype, or is a dimension that has a face or stands before such an argument)
  WRITE: in the call `f (record {}) n` pass `a` itself: its type has one element, so the call means the same

match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype: the first of the reach itself
  the recursion on `l` must generalize every argument from `i` on, since index 1 of its type names that argument, and `i` among them cannot be bound again (it stands at a pretype, or is a dimension that has a face or stands before such an argument)
  WRITE: declare `i` after `l`; and so every other argument among them that is a dimension or stands at a pretype

match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype: the call changes the entry itself
  the recursion on `l` must generalize every argument from `a` on, since the call `f (suc a) n` passes something else at argument 1 (`a`), and `a` among them cannot be bound again (it stands at a pretype, or is a dimension that has a face or stands before such an argument)
  WRITE: in the call `f (suc a) n` pass `a` itself: no order of the arguments lets a call change it

match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype: the same, where the clause does not name it
  the recursion on `l` must generalize every argument from `a` on, since the call `f (suc a) n` passes something else at argument 1 (`a`), and argument 1 (`a`) among them cannot be bound again (it stands at a pretype, or is a dimension that has a face or stands before such an argument)
  WRITE: name argument 1 (`a`) on the left, and in the call `f (suc a) n` pass argument 1 (`a`) itself: no order of the arguments lets a call change it

match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype: in a block of functions, on an argument that no clause names
  the recursion on argument 2 (`x`) must generalize every argument from `φ` on, since in a block of functions that is all that stands before it, and `φ` among them cannot be bound again (it stands at a pretype, or is a dimension that has a face or stands before such an argument)
  WRITE: declare `φ` as a module's parameter, and with it every other argument that is a dimension or stands at a pretype: `mod _ (…) where` around the `mutual` block

match-index-of-the-recursion-is-neither-fixed-nor-a-variable
  antt cannot recurse on `x`: index 1 of its type holds `k x`, which is neither a variable nor free of the function's arguments
  WRITE: put a new variable `v` at index 1 of the type of `x`, and take the equation `Id _ v (k x)` as a further argument after `x`

match-index-of-the-recursion-is-neither-fixed-nor-a-variable: a variable at a pretype
  antt cannot recurse on `x`: index 2 of its type holds `n`, a variable at the pretype `T b`: a recursion binds the variables in its argument's indices again, and one at a pretype cannot be bound again
  WRITE: declare `n` as a module's parameter, with whatever its type names, if every call passes it on as it is; else give it the type `ℕ`

match-call-lacks-the-constructor-of-the-pattern
  in the call `f zero n`, argument 1 (`a`) is `zero`, where the pattern has the constructor `suc`
  PERHAPS: pass a value that begins with `suc` at argument 1 (`a`), or declare the argument on which the function recurses before it

match-call-changes-an-argument-that-the-recursion-keeps: a call of the function itself: the argument is named
  the call `f (suc a) n` changes argument 1 (`a`), which stands before all that the recursion generalizes: it passes `false`, where `true` is wanted (at type `Bool`)
  WRITE: declare argument 1 (`a`) after the first argument that the calls change

match-call-changes-an-argument-that-the-recursion-keeps: a call of another member of the block: the number alone
  the call `f (suc a) n` changes argument 1, which stands before all that the recursion generalizes: it passes `false`, where `true` is wanted (at type `Bool`)
  WRITE: declare argument 1 after the first argument that the calls change

match-call-changes-an-argument-that-the-recursion-keeps: the call leaves the argument unwritten
  the call `f (suc a) n` changes argument 1 (`a`), which stands before all that the recursion generalizes: it passes `false`, where `true` is wanted (at type `Bool`); the call leaves that argument unwritten
  WRITE: write argument 1 (`a`) out at the call `f (suc a) n`, or declare it after the first argument that the calls change

match-call-changes-an-argument-that-the-recursion-keeps: the argument stands at a pretype
  the call `f (suc a) n` changes argument 1 (`a`), which no recursion generalizes, since its type is a pretype: it passes `false`, where `true` is wanted (at type `Bool`)
  WRITE: pass argument 1 (`a`) on as the clause has it

match-call-changes-an-argument-that-the-recursion-keeps: the call leaves out an argument at a pretype
  the call `f (suc a) n` leaves out argument 1 (`a`), which no recursion generalizes, since its type is a pretype
  WRITE: write argument 1 (`a`) out at the call, as the clause has it (a `_` on the left needs a name first)

match-call-changes-an-argument-that-the-recursion-keeps: the call leaves out an implicit field
  the call `f (mk v) n` leaves the implicit field `k` of `mk` at argument 1 unwritten, which counts as passing it on unchanged, and changes it: it passes `false`, where `true` is wanted (at type `Bool`)
  WRITE: write the implicit field `k` of `mk` at argument 1 out at the call, as `{k = false}`; if that is refused too, declare the argument that gets smaller first

match-call-changes-an-argument-that-the-recursion-keeps: the call has a blank in a tuple
  the call `f (_ , v) n` leaves component 1 of the tuple at argument 1 unwritten, which counts as passing it on unchanged, and changes it: it passes `false`, where `true` is wanted (at type `Bool`)
  WRITE: write component 1 of the tuple at argument 1 out at the call; if that is refused too, declare the argument that gets smaller first

match-call-changes-an-argument-that-the-recursion-keeps: an outer recursion keeps the argument
  the call `f (suc a) n` belongs to a recursion inside another one, and changes what the outer one holds fixed in argument 1 (`a`): it passes `false`, where `true` is wanted (at type `Bool`)
  WRITE: move the inner recursion into a function of its own, or write out each blank in argument 1 (`a`) at the call `f (suc a) n`

match-call-leaves-to-a-tactic-an-argument-that-the-recursion-keeps: a call in a tactic's list
  the call `f _ n` leaves argument 1 (`a`) for the tactic to find, but the induction hypothesis holds only at the value that this clause has there
  WRITE: write argument 1 (`a`) out at the call `f _ n`, or declare it after the argument that gets smaller

match-equation-of-a-call-fails: a call, with arguments to write out
  the call `f a n` does not fit the induction hypothesis: its index 1 gives `suc m` and `m` (at type `ℕ`)
  WRITE: write out arguments 1, 2 at the call `f a n`

match-equation-of-a-call-fails: a call, with none
  the call `f a n` does not fit the induction hypothesis: its index 1 gives `suc m` and `m` (at type `ℕ`)

match-equation-of-a-call-fails: the type of an argument
  the call `f a n` does not fit the induction hypothesis: what it passes at argument 1 has the type `false`, where `true` is wanted (at type `Bool`), since the call changes something that the recursion keeps as in the clause's pattern
  WRITE: declare the argument that gets smaller before those that the call `f a n` changes

match-equation-of-a-call-fails: a hypothesis's name in an elim expression
  `h` names a hypothesis that cannot be had: its field's type is no instance of the type that is matched on: index 1 gives `suc m` and `m` (at type `ℕ`)
  WRITE: write the field's pattern alone, or match at a type whose index is a variable, or write the motive: `elim e as (λ k x. …) [ … ]`

match-no-expected-type
  an `elim` with no motive needs a type to be checked against, and none is known here
  WRITE: annotate the `elim`, `the T (elim …)`, or write its motive, `elim e as (λ x. …) [ … ]`

match-argument-of-a-call-is-at-no-record-type
  where the pattern has a tuple or a record the call `f a n` passes `a`, and its type, `ℕ`, is a data type

match-blank-of-a-hypothesis-undecided
  `h` names a hypothesis that cannot be had: the `elim` opens implicit argument 1, and the field's type, `T b`, does not decide it in `Fin (suc n)`
  WRITE: if the recursion changes no implicit argument, bind them on the left, as in `f {A} {B} = elim [ … ]`; else write the function by clauses and call it on the field with the implicit argument written, or write the motive: `elim e as (λ k x. …) [ … ]`

match-needs-what-is-still-open: the metavariable and the value are known
  the match cannot go on until `?0` is known: it has to look into `g a`
  WRITE: replace that `_` with the term it stands for

match-needs-what-is-still-open: an `elim` with no scrutinee, at a type that is itself what is open
  `elim [ … ]` without a scrutinee is a function of the value it matches, but the type expected here is not yet determined: it waits for `?0`
  WRITE: replace that `_` with the term it stands for

match-needs-what-is-still-open: an `elim` on what has a type that is itself what is open
  the type of what this `elim` matches on here is not yet determined: it waits for `?0`
  WRITE: replace that `_` with the term it stands for

match-needs-what-is-still-open: an `elim`: something else that is stuck on what is open
  the match cannot go on until `?0` is known
  WRITE: replace that `_` with the term it stands for

match-needs-what-is-still-open: an `elim`: the type of an argument of the form's own function
  the match cannot go on until `?0` is known: it has to look into `T b`
  WRITE: replace that `_` with the term it stands for

match-needs-what-is-still-open: a level's metavariable
  the match cannot go on until `?ℓ0` is known: it has to look into `g a`
  WRITE: put `c …` where its data type is known

match-needs-what-is-still-open: neither is
  the match cannot go on until something that is left open is known
  WRITE: write out the type or the argument that is left open
