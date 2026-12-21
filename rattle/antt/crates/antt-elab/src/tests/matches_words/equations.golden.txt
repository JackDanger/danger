The words of a match's refusals, on samples built by hand: crates/antt-elab/src/tests/matches_words/equations.rs; matches_words.rs beside that folder says how to renew this file.

match-argument-at-a-pretype-depends-on-what-is-matched-on: what its type names has not been sought
  `y` cannot be bound again (it stands at a pretype), and its type depends on `a`, which is matched on — in the case `f a (suc n)`
  WRITE: name `a` whole and match on it in the body; a body that is nothing but `elim y [ ]` counts as such a match: write it under a `let`, as in `let z = … in elim y [ ]`

match-argument-at-a-pretype-depends-on-what-is-matched-on: its type names a later argument
  `y` cannot be bound again (it stands at a pretype), and its type depends on `n`, which stands after `a`, which is matched on — in the case `f a (suc n)`
  WRITE: declare `n` before `a`, or name `a` whole and match on it in the body; a body that is nothing but `elim y [ ]` counts as such a match: write it under a `let`, as in `let z = … in elim y [ ]`

match-argument-at-a-pretype-depends-on-what-is-matched-on: its type names what is matched on
  `y` cannot be bound again (it stands at a pretype), and its type depends on `a`, which is matched on — in the case `f a (suc n)`
  WRITE: name `a` whole and match on it in the body; a body that is nothing but `elim y [ ]` counts as such a match: write it under a `let`, as in `let z = … in elim y [ ]`

match-equation-changes-the-type-of-an-argument-at-a-pretype
  cannot solve the index equation `suc m` = `n`: that would change the type of `y`, which cannot be bound again (it stands at a pretype) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: write a variable for the pattern `c`, and match on that variable in a `where` function that takes it, the variables in its type and what depends on them, and `y` at a type that is no pretype, or not at all

match-equation-changes-the-type-of-an-argument-at-a-pretype: its type names a later argument
  cannot solve the index equation `suc m` = `n`: that would change the type of `y`, which cannot be bound again (it stands at a pretype) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `z` before `p`, or write a variable for the pattern `c`, and match on that variable in a `where` function that takes it, the variables in its type and what depends on them, and `y` at a type that is no pretype, or not at all

match-equation-changes-the-type-of-an-argument-at-a-pretype: at a record type
  cannot solve the index equation `suc m` = `n`: that would change the type of `y`, which cannot be bound again (it stands at a pretype) — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: declare the parts of `p` as arguments of their own

match-equation-solves-a-field-by-what-stands-after-it: what it hangs on is known
  cannot solve the index equation `suc m` = `n`: the constructor's field `m` would be solved by the other side, which depends on `z`, and that has come to stand after the field — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `z` before the argument whose index the field was found in

match-equation-solves-a-field-by-what-stands-after-it: it hangs on a field of a pattern, which is declared nowhere
  cannot solve the index equation `suc m` = `n`: the constructor's field `m` would be solved by the other side, which depends on `z`, and that has come to stand after the field — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument

match-equation-solves-a-field-by-what-stands-after-it: an earlier equation has solved a variable at a record type whole
  cannot solve the index equation `suc m` = `n`: the constructor's field `m` would be solved by the other side, which depends on `z`, and that has come to stand after the field: an earlier equation has solved `a` whole, which leaves the constructor's fields in the order in which they are declared — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: declare the parts of `a` as arguments of their own, or write a tuple or a record's pattern for `a`

match-equation-solves-a-field-by-what-stands-after-it: the variable that was solved whole stands at a declared record, where no tuple pattern can be written
  cannot solve the index equation `suc m` = `n`: the constructor's field `m` would be solved by the other side, which depends on `z`, and that has come to stand after the field: an earlier equation has solved `a` whole, which leaves the constructor's fields in the order in which they are declared — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: declare the parts of `a` as arguments of their own, or write a record's pattern for `a`

match-equation-solves-a-field-by-what-stands-after-it: it has not been sought
  cannot solve the index equation `suc m` = `n`: the constructor's field `m` would be solved by the other side, which depends on a later argument, and that has come to stand after the field — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare what the equation's other side depends on before the argument whose index the field was found in

match-equation-sides-are-the-same: the two sides are one
  cannot solve the index equation `suc m` = `n`: its two sides are equal already, and antt does not delete an equation (that would be axiom K) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: state the function at two different indices, as at `Id A a b`, and use it at `a` and `a`

match-solving-an-equation-leaves-behind-what-depends-on-it: it hangs on a later argument
  cannot solve the index equation `suc m` = `n`: solving `n` leaves `v` where it is, and the type of `v` depends on `p`, which stands after `n` — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `p` before `n`

match-solving-an-equation-leaves-behind-what-depends-on-it: it hangs on the solved variable itself
  cannot solve the index equation `suc m` = `n`: solving `n` leaves `v` where it is, and the type of `v` depends on `n` itself — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `v` after the argument that is matched on here

match-equation-solves-across-a-dimension-with-faces: something can be moved
  cannot solve the index equation `suc m` = `n`: `n` stands before a dimension that has faces, and nothing before such a dimension is solved from behind it — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `z` before the argument whose path constructor is matched, or match the latter in the body by `elim`

match-equation-solves-across-a-dimension-with-faces: something can be moved, at a record type
  cannot solve the index equation `suc m` = `n`: `n` stands before a dimension that has faces, and nothing before such a dimension is solved from behind it — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `z` before the argument whose path constructor is matched, or match the latter in the body by `elim`, or declare the parts of `n` as arguments of their own

match-type-of-an-equation-depends-on-what-it-solves
  cannot solve the index equation `suc m` = `n`: its type depends on `z`, which stands after `n` — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `z` before `n`

match-type-of-an-equation-depends-on-what-it-solves: on the variable itself
  cannot solve the index equation `suc m` = `n`: its type depends on `n` itself — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument, and decide that equation in the body

match-equation-solves-a-variable-by-what-stands-after-it: a crossing
  cannot solve the index equation `suc m` = `n`: `n₁` would be solved by the other side, which depends on `n₂`, declared after `n₁` — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `n₂` before `n₁`, or keep the signature: write a variable for the pattern `c`, and match on that variable in a `where` function that takes `n₂` and then `n₁` as arguments

match-equation-solves-a-variable-by-what-stands-after-it: a crossing of two declared arguments, in the text's order
  cannot solve the index equation `suc m` = `n`: `n₁` would be solved by the other side, which depends on `n₂`, declared after `n₁` — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare `n₂` before `n₁`, or keep the signature: write a variable for the pattern `c`, and match on that variable in a `where` function that takes `n₂` and then `n₁` as arguments

match-equation-solves-a-variable-by-what-stands-after-it: a crossing of two declared arguments, the later typed over the earlier
  cannot solve the index equation `suc m` = `n`: `n₁` would be solved by the other side, which depends on `n₂`, declared after `n₁`, and whose type names `n₁` — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: first state the type of `n₂` without `n₁`, if it can be; then declare `n₂` before `n₁`, or keep the signature: write a variable for the pattern `c`, and match on that variable in a `where` function that takes `n₂` and then `n₁` as arguments

match-equation-solves-a-variable-by-what-stands-after-it: a crossing: the later is a field of a pattern, the earlier an argument that no clause names
  cannot solve the index equation `suc m` = `n`: argument 1 (`x`) would be solved by the other side, which depends on `z`, which the match binds after argument 1 (`x`) (`z` is bound in the pattern of argument 2) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: write a variable for the pattern `c`, and match on that variable in a `where` function that takes `z` and then `x` as arguments

match-equation-solves-a-variable-by-what-stands-after-it: a crossing: the earlier is a component of a variable that the equations opened
  cannot solve the index equation `suc m` = `n`: `env.constants` would be solved by the other side, which depends on `k`, declared after argument 1 (`env.constants` is a component of `env`, argument 1) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: write a variable for the pattern `c`, and match on that variable in a `where` function that takes `k` and then `env` as arguments

match-equation-solves-a-variable-by-what-stands-after-it: a crossing: and that variable is an implicit argument that no clause binds
  cannot solve the index equation `suc m` = `n`: `env.constants` would be solved by the other side, which depends on `k`, declared after argument 1 (`env.constants` is a component of `env`, argument 1) — in the case `f a (suc n)`, at type `ℕ`; `env` is an implicit argument, which no clause binds
  WRITE: bind what is passed over, as in `f a (suc n)`; then write a variable for the pattern `c`, and match on that variable in a `where` function that takes `k` and then `env` as arguments

match-equation-solves-a-variable-by-what-stands-after-it: a crossing: the match binds them against the text's order
  cannot solve the index equation `suc m` = `n`: `w` would be solved by the other side, which depends on `q`, which the match binds after `w` (`q` is bound in the pattern of argument 1) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: write a variable for the pattern `c`, and match on that variable in a `where` function that takes `q` and then `w` as arguments

match-equation-solves-a-variable-by-what-stands-after-it: a crossing: what it hangs on has not been sought
  cannot solve the index equation `suc m` = `n`: `n₁` would be solved by the other side, which depends on a later argument, bound after `n₁` — in the case `f a (suc n)`, at type `ℕ`
  WRITE: declare what the equation's other side depends on before `n₁`

match-equation-solves-a-variable-by-what-stands-after-it: the other side depends on the variable itself
  cannot solve the index equation `suc m` = `n`: `n` would be solved by the other side, which depends on `n` itself — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument, and decide that equation in the body

match-side-of-an-equation-at-a-record-type-may-become-a-variable: a part of the side can change
  cannot solve the index equation `suc m` = `n`: it stands at a record type; `g a` computes further at other values of `g`, which is bound outside the match; antt cannot tell that `suc m` never becomes `n` itself, or a part of it, which it would solve whole: so it can neither take the equation apart nor solve it — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: declare the parts of `n` as arguments of their own, or state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument

match-side-of-an-equation-at-a-record-type-may-become-a-variable: a part is stuck on a sealed definition
  cannot solve the index equation `suc m` = `n`: it stands at a record type; `g a` computes further where `g`, which is sealed here, is unfolded; antt cannot tell that `suc m` never becomes `n` itself, or a part of it, which it would solve whole: so it can neither take the equation apart nor solve it — to compute this value further antt would have to unfold `g`, which does not unfold here: if the body needs it, name it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`) — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: mark `g` `abbrev` where it is declared (it can be one if it unfolds nothing itself), put it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block), declare the parts of `n` as arguments of their own, or state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument

match-side-of-an-equation-at-a-record-type-may-become-a-variable: a part is stuck on a sealed definition that this module may not unfold
  cannot solve the index equation `suc m` = `n`: it stands at a record type; `g a` computes further where `g`, which is sealed here, is unfolded; antt cannot tell that `suc m` never becomes `n` itself, or a part of it, which it would solve whole: so it can neither take the equation apart nor solve it — to compute this value further antt would have to unfold `g`, which does not unfold here: use a lemma about it, or unfold `K`, if the library has a list `pub unfolding K = …` for it (this module may not unfold it by name: not marked `unfoldable`) — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: if `g` is yours to change, mark it `abbrev` where it is declared (it can be one if it unfolds nothing itself); else declare the parts of `n` as arguments of their own, or state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument

match-side-of-an-equation-at-a-record-type-may-become-a-variable: a part is stuck on a definition with holes
  cannot solve the index equation `suc m` = `n`: it stands at a record type; `g a` computes further once the holes are filled: `g` stands by its signature alone, since it or its `mutual` block has holes, or it was refused; antt cannot tell that `suc m` never becomes `n` itself, or a part of it, which it would solve whole: so it can neither take the equation apart nor solve it — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: fill the holes of `g`, or mend its body

match-side-of-an-equation-at-a-record-type-may-become-a-variable: why a part may compute further is not seen at its head
  cannot solve the index equation `suc m` = `n`: it stands at a record type; `g a` may compute further; antt cannot tell that `suc m` never becomes `n` itself, or a part of it, which it would solve whole: so it can neither take the equation apart nor solve it — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: declare the parts of `n` as arguments of their own, or state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument

match-side-of-an-equation-at-a-record-type-may-become-a-variable: every part is a component of the variable already
  cannot solve the index equation `suc m` = `n`: it stands at a record type; antt cannot tell that `n` never becomes `m` itself, or a part of it, which it would solve whole: so it can neither take the equation apart nor solve it — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: declare the parts of `m` as arguments of their own, or state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument

match-no-step-solves-the-equation: near: the sides are one
  cannot solve the index equation `suc m` = `n`: its two sides are equal already, and antt does not delete an equation (that would be axiom K) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: state the function at two different indices, as at `Id A a b`, and use it at `a` and `a`

match-no-step-solves-the-equation: near: the sides convert
  cannot solve the index equation `suc m` = `n`: its two sides are equal already, and antt does not delete an equation (that would be axiom K) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: state the function at two different indices, as at `Id A a b`, and use it at `a` and `a`

match-no-step-solves-the-equation: near: the same constructor of an indexed family
  cannot solve the index equation `suc m` = `n`: both sides have the same constructor, of an indexed family, and antt does not know it to be injective: for that its declared indices must be made of its own fields, none twice, and of constructors of types whose declaration has no index and no path constructor — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: write a function that matches at a variable index `k`, with a result `F k` (`F` defined by clauses on `k`), and apply it here; for an equation `e`, `elim e as (λ k _. F k) [ refl ↦ … ]`

match-no-step-solves-the-equation: near: two constructors of a type with path constructors
  cannot solve the index equation `suc m` = `n`: both sides have a constructor, of a type with path constructors, whose constructors are neither injective nor disjoint — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument, and decide that equation in the body

match-no-step-solves-the-equation: near: a cycle at no live variable
  cannot solve the index equation `suc m` = `n`: it is a cycle, but at nothing that this match may solve or refute: a variable that is bound outside the match or stands at a pretype, or a term that is stuck — in the case `f a (suc n)`, at type `ℕ`
  PERHAPS: write the function by clauses, with that variable as an argument

match-no-step-solves-the-equation: nothing near, by clauses
  cannot solve the index equation `suc m` = `n`: neither side is an argument of this match or a field of the constructor. A computation that is stuck is not solved, nor is what is bound outside the match (a module's parameter, an enclosing function's argument) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: make what the index names an argument of the function, or state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument

match-no-step-solves-the-equation: nothing near, in an elim expression
  cannot solve the index equation `suc m` = `n`: neither side is a field of the constructor, and all that is in scope at an `elim` expression is bound outside the match, where nothing is solved — in the case `suc n`, at type `ℕ`
  WRITE: write a function by clauses, with the index's variable as an argument, or give the `elim` a motive: `elim e as (λ k _. …) [ … ]`

match-no-step-solves-the-equation: the sides are stuck on definitions that do not unfold, of which this module may unfold one
  cannot solve the index equation `suc m` = `n`: neither side is an argument of this match or a field of the constructor. A computation that is stuck is not solved, nor is what is bound outside the match (a module's parameter, an enclosing function's argument) — it is stuck on `g`, which does not unfold here — to compute this value further antt would have to unfold `h`, which does not unfold here: use a lemma about it, or unfold `K`, if the library has a list `pub unfolding K = …` for it (this module may not unfold it by name: not marked `unfoldable`) — in the case `f a (suc n)`, at type `ℕ`
  WRITE: name `g` on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block); if the equation is still not solved, make what the index names an argument of the function, or state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument
