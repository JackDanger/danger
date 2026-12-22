# AnTT's primer, the fine print of §2 and §3: the loop, goals, printed terms, errors, finding things

The short form is `primer.md`, beside this page, under the same section numbers.
Read that first.
`rg -n '^#' docs/primer-goals.md` lists what is here.
AnTT's tests (`crates/antt/tests/primer.rs`) check the snippets, the quoted output and the errors named.

## 2. The loop: `antt check`, holes `?`, probes `{! e !}`, goals, errors, exit status

### 2.1 What to run: a file, a project, a scratch file

```
antt check --allow-holes FILE    # your working command: one file
antt check --allow-holes DIR     # the whole project (DIR holds antt-project.json), or one library of it (DIR is its `src`)
antt check DIR                   # the finishing line: exit 0 only when no hole and no error is left (for one FILE, or one library's `src`: in it and in all that it uses)
```

A source file is checked only as a module of a library; a core file (`.core.antt`, §3) is checked by itself.
An `antt-project.json` in the file's folder or above must name a library whose `src` holds the file; where none stands there, the nearest one in or above the working directory.
`mod` lines must lead to the file from the library's root module, `src/Lib.antt` (§4.8).
For a scratch file, call it `Lib.antt`, so that it is a root itself, and put an `antt-project.json` beside it that holds `{"name": "scratch", "src": "."}`.

A check of the project's directory goes through every module of the library and of all that it mounts, the dependencies' hundreds included, and prints a line for each.
A check of your library's `src` goes through your modules, and of the dependencies only what those reach.
Both count the holes, and show their goals only under `--goals`. Or check the file to see its goals.
Keep only what is not finished, your modules' notes and the count lines (over the project's directory the dependencies' notes stay too):

```
antt check src 2>&1 | grep -v -e 'admitted (unchanged' -e ' 0 rejected, 0 with holes'
```

### 2.2 `--allow-holes`, the cache, holes `?` and `?name`, probes `{! e !}`, and `_`

- `--allow-holes`: a definition whose signature is fine and whose body has holes is admitted by its signature, as an opaque constant, so what uses it still checks.
  So is one whose body is refused or leaves a blank undetermined; it stays refused.
  Not if it met a limit, holds a probe or stands in a `mutual` block.
  An `abbrev` that leaves a level to its body is so admitted only with holes: if the rest decides the level and calls no tactic.
  Such a definition is not admitted if its type is a pretype, as `(i : 𝕀) → A` with no bracket (`primer-cubes.md`); one with a hole is.
  No definition is admitted under an `unfolding` line that names something not in scope, or something that may not be unfolded there.
  A second `unfolding` line is an error outside the definition: the definition is admitted and both lines count, but the file stays refused.
  Nothing of its body computes until the holes are filled, whatever an `unfolding` line says, and a type mismatch between types that name it says so.
  Without the flag it is not admitted, and everything that uses it is refused with `DependsOnUnadmitted`.
  A `data` or `record` declaration with a hole is not admitted under the flag either.
  A bare `name = ?` gets no goal block: for the one you work on, write the binders, `name x y = ?`, or name the hole, `name = ?h`.
- The cache: what has not changed since AnTT last checked it is taken from the cache on the recorded verdict, neither elaborated nor checked again, and the summary line says how much.
  That holds under one `--step-limit`: the first run under another checks everything again.
  `--no-cache` reads nothing from the cache and writes nothing to the cache.
  `--no-cache` checks everything from source, including the modules that the file uses.
  Checking with `--no-cache` is slower.
  `--no-cache` is what to run where a verdict must rest on nothing on disk, as at a hand-over.
- A hole is `?`, or `?name` to label it (a name that is not all digits).
  It can stand anywhere a term is checked against a known type, and anywhere a type is written (`(x : ?) → …`, `let y : ? = …`; the goal reads `Type ?ℓ0`).
  It cannot stand for a level (a `Parse` error) or for a dimension (a `TypeMismatch`).
  Nor for a face `φ`, or for an end of a path constructor; and in the value that an `open` line opens, or among a `use` line's arguments, it is a `Parse` error.
  With a hole in its signature a declaration is never admitted, but its body is read and its other goals are shown (not in a `mutual` block, which stops at its signatures).
  While a member of a `mutual` block is a hole that matches on nothing, AnTT doesn't check that calls between members get smaller.
  If a pattern in the block names a `pattern abbrev` or a constructor of a type with a path constructor, the block is refused: split that hole's argument first.
  A match or a tactic's call that has to look into a hole, as in `(?, search)`, is refused until the hole is filled: fill that one first.
  So is a call whose goal only names the hole, as `c` in `record { e = mk f ?law; c = search L }`: write `e` as a record, or state the goal, `let it : Q f = search L in it`.
  `{! e !}` is a probe: a hole with a candidate in it.
  You get the goal and, if `e` does not fit, why.
  If nothing is said beyond the goal, or only a note of a tactic in `e`, `e` fits: delete the braces.
  The declaration itself is judged as if the probe were a bare `?`, and `e` fits if the declaration with `e` in the probe's place, your other probes still holes, is not rejected.
  So the reason given is the error that you would get with the braces deleted, and it can point outside `e`.
  Two probes that each fit may not fit together.
  A line saying that something waits "for a hole outside them" means that `e` is not refused so far: the rest is checked when that hole is filled.
  A line saying that something was not determined means that `e` is not refused, but that the declaration will not be admitted until that is written out.
  `e` has to parse: a parse error there stops the file, like any other.
  At the head of an application, `{! f !} x`, and where no type is expected, `let y = {! e !} in …`, `e` is part of the text, and its type is the goal.
  An error in `e` there is the declaration's error.
  A scope error that follows a use in `e` of syntax that a `use` line brought (`⟦ … ⟧`) is also the declaration's error.
  Each probe costs one more check of its declaration.
  A probe that AnTT does not judge has a note that begins `probe not judged:` and says why; these four are among the reasons.
  One reason is that the probe stands outside a function's signature and clauses.
  Another reason is that the probe stands inside another probe.
  Another reason is that the probe stands in text that a plug-in left out.
  Another reason is that the probe's declaration has an error even with a bare `?` there.
- `_` is not a hole.
  It asks AnTT to infer the term, and you hear of it only if it stays unsolved.
  It can also stand for a level (`Type _`, `f {_, ℓ}`) and where a type is written (`let h : Vec ℕ _ = …`, `A → _`).
  In a signature only the signature decides it: `e : ℕ → _` stays unsolved.
  But in a record's or a data type's sort it is the greatest level of what the type holds: `record R : Type _`, `Type (2 ⊔ _)`.
  And the body of a non-recursive `abbrev` with no `unfolding` line decides the levels that its signature leaves open.
- `?12` is how a goal shows a term that is not yet decided, and `?ℓ3` a level.
  A `?` and then digits alone names no hole: AnTT reads it as `_`, together with its arguments and projections.
  So `Vec ℕ (?0 k)`, `Vec ℕ (?0 (suc k))` and `Vec ℕ (?0 k).0` are read as `Vec ℕ _`.
  An argument is typed first, and refused if it has no type, unless it is a variable or a literal (a numeral, `0`, `1` or a quoted text).
  No argument decides the blank.
  Where a level is written, `?ℓ3` is read as `_` too.
  So most goals that show one can be pasted back as they stand, and a note says what `?0` was read as.
  It fails where a variable is shown under a primed name, `k'`.
  It fails where you paste it at another place and one of the variables is not in scope there.
  It also fails where nothing expects a type of the blank.
  A level's blank under `⊔` is read: `ℓ ⊔ ?ℓ3` stands for some level that is at least `ℓ`.
  `ℓ ⊔ (?ℓ3 + 1)`, where the blank has an offset and the parameter has none, can stay undecided, so a goal shows `_` for such a level.
  The number says nothing: `?0` written twice is two blanks.
  So a goal mostly binds a blank that stands in it twice, or that an `elim` eliminates, once: `let b : ℕ = ?0 k in Two b b`. Paste the `let` with the rest.

### 2.3 How to read a goal: the context, `⊢`, `(computed: …)`, `(unfolded: …)`, `?14`

What a check of `docs/primer/src/Holes.antt` prints for its third hole, `sym (sym (𝓜.comm a u ∙ {! hu u !}))`:

```
src/Holes.antt:19:49: goal ? in `unit_right₃`
    A : Type ℓ
    ◌⊓◌ : A → A → A
    𝓜 : IsMeet A ◌⊓◌
    u : A
    hu : IsUnit ◌⊓◌ u
    a : A
  ⊢ u ⊓ a ≡ a
  the term in the hole does not fit: expected type `u ⊓ a ≡ ?7 A ◌⊓◌ 𝓜 u hu a`, but this has type `u ⊓ u ≡ u` — here `?7` is the implicit argument {c} of `◌∙◌` (introduced at 19:36)
```

How to read it:

- The context comes first, one binder a line, outermost first, but each behind those that its type names.
  Under them may stand the fields of a variable of a declared record, or of an `abbrev` for a record type with labels, what a match solved, and the `unfolding` line.
  A block's parameter, a `let`'s variable and an instance argument get no lines for their fields.
  At most 96 fields and 24 opened names are listed. The declaration's next hole may say "(opened names and fields as in the goal above)".
  Behind a field's or an opened name's line, `(implicit: {x})` says that `x` is implicit, though the type shows it as explicit: do not paste that remark.
  Such a line leaves out its leading implicit binders at a record with no field, such as `Unit`, if the rest of the type doesn't name them.
  A field's line has one type, computed where that is much shorter. If it is too wide it is cut, with ` …`: `let h = r.x in ?` shows it whole.
  What a match solved, what a `let` or a λ's tuple pattern binds, and what an `open` line names, is shown with its value, behind `≔`.
  The names of an `open` in a `where` block have no line if it opens a call, as in `open mk k use e`.
  `h ≔ … : T` leaves out a `let`'s value that is longer than a line or would name a stuck `unfold … in`, since your text has it; so does the line of a tuple that a `let` takes apart.
  It is shown if it holds a hole or an open blank, if a type names `h` in a goal that is too large to write out, or if a line shows `x.@unfold-1`. `antt report` has it.
  An entry marked `(not in scope)` is a binder your text did not name, usually an implicit of the signature: bind it on the left, `foo {a} ⦃m⦄ h = …`.
  In a record's field bind it by `λ {a} x. …`.
  A binder that a later one of the same name hides is marked so too, and has a prime: rename one of the two.
  If it is shown with a prime that the signature does not have, `two'`, and is no field (below), then `two` means something else at the hole.
  Bind it as `foo {two = two'} h = …`, and what the goal shows can be pasted as it stands.
  In a case of an `elim`, or under a constructor's pattern, it is an implicit field of the constructor: name it in the pattern, `cons {n = m} a w`.
  Such a field has a prime, `n'`, if the signature calls another argument `n`.
  Under a record's pattern it is a field under `..` or `_`: name it there, `record { a = x; b = y }`.
  Under a catch-all it is a field of the case at hand (`n ≔ suc x`): give that case a clause of its own to name it.
  A hole there has a goal for each case, and such a goal may paste back only in a clause for that case alone.
  Cases in which the goal and the hypotheses' types read alike share one, whose lines may say "(in the first of several cases with this goal)".
  The tuple that a `let` or a λ takes apart can be marked `(not in scope)` too: use the names that the pattern binds, and `(a, b)` for the whole.
  A `let` that a later binder of the same name hides mostly has no line: its value is written where its name would stand.
- After `⊢` a short goal stands mostly as the statement was written, and then comes a second form of the same type, if that reads otherwise.
  A call or a type that is the definition of a `let` shows the name of the `let`, also where you wrote it out.
  Where the type holds a hole or a blank that is not decided, or takes over 200,000 steps to compute, "(normal form not shown: …)" may stand there instead.
  `(computed: …)` is the type with each call computed as far as its clauses fire, and a long call replaced by what it unfolds to, if that is much shorter.
  After a split it shows what the clauses have computed: `⊢ plus (suc n) m ≡ plus m (suc n)  (computed: suc (plus n m) ≡ plus m (suc n))`, and why `plus m (suc n)` waits.
  A call that stands there is stuck, and keeps its name, unless its clause gives a λ, or it stands under a λ that is an argument: then it may be left as written.
  A λ over a dimension or a face is gone under.
  A `let`'s name mostly stays if nothing computes in its value. After `let a = c.args`, the goal has `a.k` for `c.args.k`, also where you wrote `c.args.k`.
  The value takes the name's place if it is a variable.
  It may do so if it is a definition, closed data or a recursive call, or if the name reaches the goal only as an argument, as in `lemma a ?`.
  In the unfolded form every `let` is written out; so is a signature's, or one in a refusal, unless that takes over 65,536 steps.
  Then "(computed from:" may hold the stated type with `let`s of AnTT's own, `let s : ℕ = … in`, for what repeats. It pastes back.
  A definition that only stands for something (`a ≡ b`, `x < y`) stays as it is, unless opening it lets a clause or a projection fire, or makes a long call much shorter.
  One that stands for a call of another such definition gives way to that call if a clause then fires among the call's arguments.
  So with `Longer s t = len t < len (cons 0 s)`, `Longer s t` reads `len t < suc (len s)`.
  That holds of a definition that stands for a type: one that makes a term gives way only where that makes a long call much shorter.
  But in some places the type alone tells how a proof begins.
  These places are the type itself, the result of a `→`, and the parts of a `×`.
  In these places, a definition that stands for a function type, a tuple type or a record type is opened, if it unfolds there.
  So a goal `Computes body` reads as the nest of `→` and `×` that your λs and tuples have to follow.
  A definition that stands for one of its own arguments is opened there too: with `Same X = X`, `Same (a < b)` reads `a < b`.
- A goal whose two forms take over 160 bytes together, and whose computed form is a `→` or a `×`, is laid out BY SHAPE.
  The computed form comes first:

  ```
    ⊢ (s : L ℕ) →
          0 < len s
        × ( ( T (ltb 0 (len s)) →
                suc (len s) ≡ len s )
        × ( T (not (ltb 0 (len s))) →
                Unit {0}
              × suc (suc (len s)) ≡ len s ))
      (computed from: Computes (seq (load 0) (test 1 skip (load 0))))
  ```

  Each line is one thing that your proof supplies or is given.
  `A →` wants a λ. A run of hypotheses, `A → B → C → …`, stands in one column, and what follows the last arrow stands two columns further in.
  Each part of a `×` wants a part of a tuple.
  The brackets are those of your tuples: `A × ( B × C )` wants `(a, (b, c))`, and `A × B × C` wants `(a, b, c)`.
  A pair that is the last part of a pair goes on in the same column, behind `× ( `; such brackets close together at the end (a long chain's go on, on lines of their own).
  So a proof of the goal above begins `λ s. (_, (λ t. _, λ t. (tt, _)))`.
  "(computed from: …)" is the goal as the statement was written, cut short if it is long and the display leaves nothing out.
  With nothing left out, and no line under it that says otherwise, the display pastes back where a type is written.
  Set each pasted line further in than the declaration that you paste into.
  `…` stands for what is left out, and a line under the display then says that it does not paste back.
  Such a display is shown only where the computed form is itself incomplete, or does not fit 16,384 bytes.
  Otherwise that form stands in the display's place whole, filled: as many words on each line as fit. It pastes back unless a line under it says otherwise.
  (Rarely it cannot be filled, as where one word is wider than a line: then it stands on one line.)
  Under a display that leaves something out, "(computed from: …)" holds the stated type whole, if that fits 16,384 bytes.
  "(unfolded: …)" follows, if it is whole and fits what the stated type leaves of those bytes.
  A line names the forms that leave nothing out: paste one of those, unless a line under it says otherwise.
  A goal in which nothing computes, and whose type is wider than a line, is laid out in the same way; no "(computed from: …)" stands under it.
  Two forms that have no display and do not fit a line together have a line each: the computed form, and "(computed from: …)" under it, which there holds the stated type whole.
  So it does under a computed form that is no function type and no product and is broken over lines.
  A stated type that is too wide for that line follows "(computed from:" on lines of its own, two columns further in, filled. Those lines paste back.
  A hypothesis has its type computed, if that fits a line or is much shorter; a block's parameter only if its line would be too wide. So `let h = e in ?` often shows what the type of `e` comes to.
  But a definition that only stands for a `→` or a `×` is, as a rule, opened after `⊢` alone: a hypothesis keeps its name.
  The computed form stands behind the stated type, `h : m + 0 ≡ n + 0  (computed: m ≡ n)`, or under it. If the stated type is too wide for its line, the computed form stands alone.
  A stated type of over 184 bytes mostly gives way to a record type with labels, even a longer one.
  What is still too wide is filled likewise: the first line behind `name : `, the others two columns in.
  So is a normal form after "(unfolded:".
  A hypothesis with a value that is too wide for a line has its type under the value, behind `:`, and each of the two is filled if it is too wide.
  A boundary too wide for a line has a line for each face.
  Of a value or a normal form that 24 lines do not hold, only the first 150 bytes may be shown. `antt report` has the rest.
  More lines can stand under a display.
  "(`s` is not in scope at this hole…)": your text did not name that binder. Bind it on the left first, as for an entry marked `(not in scope)`: `foo {a} {b} h = …`.
  "(`‹private lib.M.f›` cannot be named from this module…)": if you need to name the item, mark it `pub` where it is declared.
  The mark `‹out of reach …›` is told of further down, with the names of other modules.
  A goal whose context shows an item in a mark, or whose type does while no line names it, has a line too:
  "(… mark an item that antt has no text for here, so a form that holds one does not paste back. Put `_` for the term that holds the mark: antt fills it in if it can infer it)".
  A goal shows `_` for what an `unfold … in` gives if its type plainly has one element at most (an equation of numbers, a negation), and a line says so.
  So has a goal that shows the constant of such a form, `x.@unfold-1`. Where what it names unfolds, a goal shows the term after `in`, if that is not too long.
  A line of a display that would pass 190 bytes, its margin among them, is broken over lines, each piece further in.
  Where a piece is still too wide, as in a long list written `cons a (cons b …)`, or the display's room (400 lines, 16,384 bytes) is passed, the wide lines are filled:
  as many words on each line as fit.
  Where that cannot be done either, it loses what stands in its innermost brackets: `get_or b (…) 0`.
  Past that room, every branch is shown equally far down, and beyond that a function type reads `A → …` and a tuple type ends in `× …`.
  If one part alone passes 65,536 bytes, the parts after it can be missing with no `× …`: count them in the stated type.
  To see more, put the hole further in.
  `antt report` has both forms on one line each, up to 65,536 bytes (`goal.glued`, `computed`), and the lines under `by_shape.lines` and `stated_lines`.
- **A long text is shown whole or short.** `antt check` shows each text of a goal (the type in each of its forms, a line of the context, a face) whole up to 16,384 bytes, which is some 10,000 tokens.
  (Not a field's line, which is cut at its width, nor a value or an unfolded form that 24 lines do not hold: see above.)
  Of a longer one it shows the first 4,096 bytes, and then ``…[cut: the first 4096 of N bytes are shown; `antt report` has all of it]``.
  Past 65,536 bytes it says ``of more than 65536 bytes are shown; `antt report` has the first 65536``.
  "(this goal is not shown: …)" has two causes. The goal's type takes over 65,536 steps to write out, as with the unary numeral `65536`.
  Or the hole stands under very many cases or faces, and the goals are long already: then its first goals are shown.
  What is cut does not paste back. `antt report FILE` holds up to 65,536 bytes of each text: `goal.glued`, `goal.normal` (the unfolded form), `computed`.
- On one line, the second form has these marks:
  `…[not reached]` stands for a part that the display's steps did not reach.
  A hypothesis whose type is too large to write out has it too: `kp : (its type begins … …[not reached]: writing it out takes more than 65536 steps)`.
  At a large unary numeral it may be `kp : …[not reached]` alone.
  Each line after it gets only 4,096 steps. After nine lines that are too large, a goal's further ones say only "its type is not shown: …".
  A refusal's side that is too large has it too, unless the message's cap comes first.
  Where nothing fires, `(unfolded: …)` stands in its place: the normal form, with what unfolds there opened (a `pattern abbrev` or your `≡` may stay), each stuck call shown as the call.
  It can be very long.
  An argument that such a function never uses is shown as any term of its type, which may not be the one that you wrote.
  (Beside a computed form that is shown whole the normal form is not printed: `antt report` has it.)
  Of a call that has not computed at all the goal says what it waits for: ``⊢ 0 + a ≡ a  (`0 + a` computes no further: `◌+◌` matches on `a`)``.
  Of a native operation it says nothing: there `0 + a ≡ a` stands alone.
  What it waits for may be a test, `p x`, or a call that does not unfold: `pre (suc k)` computes where `pre (k + 1)` waits.
  Of a call that has matched one argument and waits on another it says ``(`le (suc n) m` is stuck on `m`)``: split on `m`.
  Such a call stays as it is written, and an argument that it has matched is not opened.
#### How terms are printed: operators, parentheses, implicit arguments, qualified names, levels, projections, paths, numbers

- Printed terms are kernel terms.
  An operator stands in its places, `m + suc n ≡ suc (m + n)`.
  An operand that is more than an application stands in parentheses.
  The exception is an operand that is in operator form itself and that the fixities read back without parentheses, as you would write it.
  Examples of such operands without parentheses are `a * b + c`, `a + b + c` under `infixl`, `x ∷ y ∷ []` under `infixr`, and `if a then b + c else d`.
  The same exception holds before an arrow, as in `a ≤ b → c`.
  The built-in `×` counts as an operator, `infixr 2`.
  Examples of `×` as an operator are `a ≡ b × c ≡ d` and `A × B → C`.
  However, a product within a product keeps its parentheses, since `A × (B × C)` and `A × B × C` are different types.
  A product with a named component also keeps its parentheses, as in `((x : A) × B x) → C`.
  An operator is written in prefix form, as in `◌+◌ m n`, in several cases.
  An operator is prefix where its name is qualified, or where the file cannot use it in operator form everywhere.
  The file cannot do so when it needs a fixity and none is in scope.
  Nor can it when another name shares a name part, or when a part is a name in the file too.
  An operator is prefix where it is a variable that no `mod _` block around the place binds.
  It is prefix too where its block has no fixity line for it and it needs one.
  (`◌⊓◌` above is a block's parameter with the line `infixl 70 ◌⊓◌` in its block, so it reads `u ⊓ a`.)
  An operator is prefix where a brace is written after it.
  An operator is prefix where it has too few arguments or too many.
  An operator is prefix in the part in which a text is cut.
  (A long type is cut at the display's cap.
  In a goal its leaves, which are what stands under its `→`s and `×`s, read as usual where they are shown whole, and the one in which the cut falls is written in full.
  In a `TypeMismatch` all leaves of such a type are written in full.)
  An implicit argument is printed as you write it, `{A = ℕ}`.
  In the types of a goal and of its context AnTT leaves them all out, reads the print back, and writes those that it can't find.
  It does the same for a hover in which the rule below writes one.
  A rule decides everywhere else: in messages, values and opened names, at a hole with several goals, and in a print that is long, is cut or holds a hole.
  It also decides where its print is no longer, and in a call with implicit arguments of the function that you are defining.
  By that rule it is left out where a later explicit argument determines it: that argument's declared type fixes it whatever the use, and the text tells the argument's type.
  Not if an earlier argument's type mentions it and that argument holds an `elim` or a record update under a λ or another binder.
  Nor if it holds a recursive call, or a constructor of a type that an enclosing `mod _` block declares.
  In rare nests, in a tactic's list or in a recursive call's argument AnTT may still need it.
  Then a pasted print is refused, and the message mostly names the argument to write.
  An argument whose type the text tells can be a definition, a data or record type, or a variable printed by the very name that you write it by.
  In a goal, an argument whose type the text tells can also be any variable that the goal's context lists with its type.
  An argument whose type the text tells can be a binder that the text shows with its type.
  Each of the kinds just listed tells its type whether it is applied or not. So can a projection from such a variable.
  It can be a constructor whose fields determine its type's parameters in the same way: `suc n`, `true` and `x ∷ []`, but not `[]`.
  Not so if another data type has a constructor of that name, unless the declared type names the data type.
  An argument whose type the text tells can be a function of a dimension, `λ (i : 𝕀). b`, if `b` is such a term.
  An argument whose type the text tells is not any other λ or its variable, a tuple, any other constructor or a number.
  In a message, an argument whose type the text tells is not a variable that AnTT has renamed or that you cannot write there.
  An implicit argument is left out too where it is the call's whole type, the place fixes that type, and the arguments of that type are numbers: `P (idf 3)`, where `P` takes a `ℕ`.
  In such a place a λ's variable tells its type.
  An instance argument is left out where AnTT finds it again: `a · b` for `◌·◌ {R = ℕ} ⦃m = nat_mul⦄ a b`.
  A goal's types, and the two types of a mismatch, leave out an instance for which the look-up finds an equal one, such as `monoid→semigroup ⦃m⦄`, where AnTT can read the print back.
  So, as a rule, does the type that `antt info` or the editor's hover gives at a place.
  Other terms write it if another instance may fit there, as under a face that can change an instance's type, or if it takes arguments or levels; `antt type` always writes it.
  So nothing is left out that the rest of the printed term, or the instances in scope, do not fix.
  A name of the file's own module is printed bare, as you write it there, and so is a name that a `use` line of your header brings (`◌≡◌`, after `from std.Path use ◌≡◌`).
  One that the line brings under another name is printed by that name (`Nat`, after `from std.Nat use ℕ as Nat`).
  A name whose module your header brings under a qualifier is printed behind it, as you write it (`Toy.IsMeet` after `use toy.Toy`, `T.IsMeet` after `use toy.Toy as T`).
  Not where the qualifier is also a type's name and the type has a member of that spelling: beside the field `R.f`, `antt type` prints `c.R.f`, and a goal prints `f`, as below.
  Where a constructor of the file shares its spelling with an imported one, the imported one is printed behind its type, `ℕ.suc n`, and an operator in prefix form.
  If the type cannot be written, it is printed through a module that passes the constructor on.
  A name of the prelude is printed bare too, and an operator of the prelude as it is written, `¬ A`.
  If your file gives such a name, say `refl`, to something else, by a declaration, a `use` or an `open` line, it is printed `Prim.refl`, and you write it so, above an `open` line too.
  In a goal or a refusal any other name is printed by its last word too, if nothing in your file's text or scope is spelled so, and its module is not below your file's own.
  An `instance` is printed whole, `⦃m = c.A.nat_mul⦄`.
  A line under the print then names the `use` lines that it supposes: `(to paste this, add: from std.List use length)`.
  Such a line may apply the module, `from c.A {ℓ} use f`: the print then leaves those levels out, and at other levels the name is printed whole.
  Add those lines to your header before you paste, or write the whole path.
  Where no path leads to the name, the line may apply a module that passes it on, `from c.Face {ℓ} use T`, and then only the line serves.
  `antt check` says the lines of a file's goals once, after the last ("for each goal above: to paste this, add: …"), unless two goals mean two things by one word or part of an operator.
  If one goal alone needs them, they stand under it.
  Where the word is taken, and in most notes, hovers on terms, `antt type` and `antt nf`, the name is qualified by library and module.
  This holds also for a name that comes from another module of your own library.
  For example, `antt type` prints `toy.Toy.IsMeet` for a `toy.Holes` that does not bring it.
  You can write a qualified name as it is printed, with no `use` line, if it is `pub` where you stand and its library is your own or one that yours declares.
  Shorter: bring the name in by a `use` line, or write it down from a qualifier that you have, as in `Circle.Winding.winding-loop` after `use std.Circle`.
  An item of a library that yours does not declare, or behind a `mod` line that is private to others, cannot be written so.
  A qualifier for a module above that line does not help: after `use A`, `A.In.x` is refused if `mod In` is private to `A`, and is not printed.
  Such an item is printed through a module that passes it on, by that module's whole path: `face.S.x` for `home.A.x`.
  Or through one that passes on the item's module: `face.S.A.x`, where `face.S` has `pub use home.A`; and so on, row after row.
  You can write that as it is printed too.
  `‹out of reach home.A.x›` is a mark: AnTT found no module through which your file can write the item.
  It looks in the modules that your file reaches through its imports, and then in all modules of other libraries. It can miss a module of your own library, or one that a host makes.
  If another module `M` that your file can name passes the item on, write `M.x`.
  Otherwise add the library `home` to your library's `mounts`, or mark `pub` the `mod` line on the way to `home.A` that is not.
  Or write `pub from home.A use x`, or `pub use home.A`, in a module that your file can name.
  An `abbrev` with no `unfolding` line of its own, private to another module or out of reach, is shown unfolded: as its body at the arguments, and if it is a function by clauses as its `elim`.
  So is a private definition that an `unfolding` line opens at the hole.
  Any other private item, or one whose unfolding is too large or could not be read, is printed as a mark, `‹private toy.Low.hid›`, or in a few places by its whole name, and you can write neither.
  A private field of another module's record is marked too, `r.‹private toy.Low.R.b›`, where the declared types tell the record; a computed form that has one is left out.
  Outside a named block, `mod X where`, a name that the block keeps is marked in the same way.
  If you need to name the item, mark it `pub` where it is declared.
  In a goal of over 65,536 bytes with all unfolded, or where a name does not unfold in its place, AnTT binds such definitions once, by `let`s of its own in front of the type.
  That text pastes back, unless it writes a private field.
  A stuck call of a `where` function that is in scope is shown by its name, `x + w l`, but for some shapes, such as a very large body, a hole in it, or a dimension or an unused argument in the call.
  Otherwise the function is shown unfolded in the same way; inside the clause that binds it such a long goal is cut.
  One that cannot be is printed as a mark, `‹where-bound toy.Low.f.@where.go›`, which you cannot write either.
  Inside the clause that binds it, write `go`, and leave out the clause's variables, which are the first arguments after the mark.
  Elsewhere, make it a definition of its own.
  `‹where-bound toy.Low.f.@unfolding›` is the mark for the body of `f` itself: write `f` where it unfolds, if your file can name it.
  Most sentences of a message write a name as a term there would; a few still write it whole.
  The rule that a name is printed as you write it has two exceptions.
  The first exception is where a variable that you wrote, or a `where` function, of the same spelling hides the name.
  In that case the name is printed whole, for example `toy.Holes.pred` under your `pred`.
  An item of another module whose module your header also brings is printed behind that qualifier, for example `Low.not` under your `not`.
  A whole name from your file's own module can be written back as it stands.
  Inside a `mod _` block that declares the item it takes the block's parameters as arguments.
  In that case a constructor that your file declares is printed behind its data type, as in `ℕ.suc`, which you can write.
  The second exception is the words that the kernel itself puts around the terms of a refusal ("constructor `toy.Holes.sq`: …").
  In those words the name is still whole.
  In the kernel's refusal of a definition, the name is also still whole.
  A definition's or a type's level arguments, `f {ℓ, κ}`, are left out where the printed arguments plainly determine each of them.
  Level arguments stay, for example, where a level stands in the result's type alone, as in `ULift {ℓ, κ} A`.
  Level arguments stay, for example, where a level is told only by a record value or a constructor.
  Level arguments stay, for example, where a level stands only in a `⊔`.
  Level arguments stay, for example, where the name is applied to nothing.
  A projection and a tuple are printed as you write them: `r.f`, `u.0`, `(a, b)`.
  A field of a value that an `open` line above the declaration opened is printed by the name that the line gave it: `a * 𝟙` after `open 𝓜 use mul as ◌*◌, one as 𝟙`.
  So is a call that the name unfolds to: `sep 𝓟 P Q` reads `P ∗ Q` after `open notation 𝓟 use ◌∗◌`, if the `abbrev` `notation 𝓟` is a record literal with `◌∗◌ = sep 𝓟`.
  (Operator form wants a fixity for the name: the field's own, or a line of the block.)
  Such a field is printed as the projection, `𝓜.mul a 𝓜.one`, in five cases.
  The first case is every text about a declaration that binds a variable or a `where` function of the name's spelling.
  The second case is where the field's own type has an implicit argument, and the print cannot tell the value's record.
  The third case is the part in which a text is cut; a call that the name unfolds to reads as the projection there too.
  The fourth case is a refusal that the kernel words itself.
  The fifth case is an opened term with more in it than variables, definitions, named types, calls and projections: `open mk zero use …`.
  A call that such a name unfolds to may still be printed by it.
  A record literal that keeps two or more fields of one value may be printed as an update, `record x {a = 0}`.
  A path applied to a dimension is printed as you write it too, `p i`, and `p i x` where it is applied further.
  A refusal that the kernel words itself prints a projection, a tuple and a path's application in the same way.
  In a source file write `p i`: AnTT refuses the character `@`.
  A path constructor is printed as you write it, `push a i`, without its type's levels and parameters.
  A point constructor is printed the same way.
  So it is in a refusal that the kernel words itself.
  A λ over a dimension is printed as you write it, `λ i. t`, in a refusal that the kernel words itself too.
  You write the surface form back, and some printed forms are not surface syntax (see `docs/primer-cubes.md`).
  A closed number is printed in digits (`2` for `suc (suc zero)`), in an error and in a goal alike; only `antt nf`, `antt type` and `antt print` write its constructors, each under its printed name.
  At the native numbers `antt nf` writes digits too, and `antt type` keeps a numeral in digits.
  You may write either, digits up to 700,000 (`NumeralTooLarge` past that; near it the stack may end first). The native numbers take larger numerals.
  A unary numeral costs time and stack by its size: half a second at 300,000, over a second at 700,000.
  A large unary number is printed `suc (suc …` and cut: `70000` is, while `30000` is still in digits.
#### Metavariables, a path's `boundary`, holes that wait, holes in a function by clauses

- `?7 A ◌⊓◌ …` is a metavariable, an implicit argument not yet determined; the legend after the dash says whose.
  It is shown applied to the variables that it may depend on, except those that you cannot write where the goal stands; an argument that is a λ or holds another metavariable is left out too.
- A hole directly under the `λ i.` of a path has one more line, `boundary i = 0 ↦ x | i = 1 ↦ y`: what the term must be at the two ends.
  So has a hole under more binders, or under a `let`. One inside a record, a tuple, an application or an `elim` (`λ i. record { f = ? }`) shows no ends.
  A filling with the wrong ends is refused with `BoundaryMismatch` at the λ.
- "accepted for now, checked again when this hole is filled: …", under a goal, names the terms whose check waits for the filling.
- A hole's type may hold something undetermined.
  In `p ∙ ?x ∙ ?y` nothing fixes the point between the two holes: both goals show it as a metavariable, the first lists it ("waits for this hole: …"), and what you write for a hole decides it.
  The chain `x ≡⟨ p ⟩ y ≡⟨ q ⟩ z ∎` names every point.
- While a hole stands in a function written by clauses, AnTT has not yet checked that its clauses hold by computation, and the kernel has not seen its body.
  So `ClauseNotConfirmed` and the kernel's own refusals come only when the function's last hole is filled, perhaps about a clause you wrote first.
  (Or probed: a probe that is the function's only hole is judged by checking the whole function with its contents in place, and is told those refusals.
  For a member of a `mutual` block that check ends before the kernel's last word on the block.)
  To have the finished clauses checked now, move the hole into a lemma of its own.
  The lemma takes what the filling will need, which is the clause's variables and the results of its recursive calls.
  For example, take `f : (n : ℕ) → T n` with `f (suc n) = ?`.
  For this `f`, write `step : (n : ℕ) → T n → T (suc n)`, `step n r = ?`, and `f (suc n) = step n (f n)`.
  The function then holds no hole: it is checked whole and only rests on one.

### 2.4 Errors by kind: `TypeMismatch`, `unsolved ?k`, `CannotInfer`, `Scope`, `Parse`, `ResourceLimit` …

An error begins `FILE:LINE:COL: Kind: `, and its message usually says what to write.
If it fits 200 bytes it is one line, which ends ` (in `decl`)`.
One that supposes `use` lines has `(to paste this, add: …)` on a line of its own.
`Parse`, `Layout`, `DependsOnUnadmitted`, `AxiomNotAccepted`, `NoModule` and an error in a `mod` line, in a header's `use` line with no terms, or at a second `unfolding` line, have no such ending.
Nor has an error at a fixity line, or at a `mod _` block that declares nothing.
A longer one begins `in `decl`: ` and mostly goes on in indented lines: first what to write, if AnTT knows that it bears on the error, then where the two sides differ.
Where nothing is said of two sides, what is wrong may stand behind what to write, after a dash.
Then come hints on what the text mentions, which may not bear on the error, and the message's own sentence.
Where the lines on the two sides show nothing (a side could not be computed; the first 4096 bytes are identical), the message's own sentence comes before them.
So it does where it fits its line and no line begins "as printed": the two types as they are written lead, and what they compute to follows.
A line "computed as far as they go, the two types differ only where …" that fits its line still leads: it says all that differs.
Each long term ends its line, after the words that lead up to it.
A long `note:` on a declaration goes on in indented lines too, a sentence to a line.

- `TypeMismatch`: expected type `X`, but this has type `Y`, both in the printed form above.
  If one type has over 160 bytes, each that is much shorter when computed is quoted computed, as a goal is, and a remark says so.
  The quotes stay if the two would then read alike, or if the message explains a blank or a variable that computing drops; the computed sides then lead.
  The `TypeMismatch` message may begin with where the two types differ as printed.
  When the two types are long, this beginning reads "as printed, the two types differ only where …", or "… first differ where …".
  If it ends "both beneath the binder `y`", the parts that it quotes show a variable that the type itself binds further out: they paste only under a `λ y.`.
  "the other beneath the binder …" says so of one part.
  When the two types print the same, this beginning says they "are identical".
  The `TypeMismatch` message may also begin with what the two types compute to, when that shows more ("computed as far as they go, …").
  It may say what a call waits for, as a goal does: "`0 + n` computes no further: `◌+◌` matches on `n`".
  The two types may show a definition that your declaration names and that does not unfold there.
  In that case, the `TypeMismatch` message also says so, and says what to write (§4.11).
  What a long `TypeMismatch` leaves out, and what to go by then:
  - `…[168 bytes]…` inside a quoted term: its middle is left out, 168 bytes of it here.
    A part in which the two types differ, or a whole computed type, over 184 bytes keeps its first 100 bytes and its last 60.
    Of two differing parts the shorter is whole up to 424 bytes, and past that keeps its first 340 and its last 60.
    Any other quoted term over 1,224 bytes keeps its first 900 and its last 300.
    The cut goes by bytes, so the place where the two differ may lie in what is left out, and such a text does not paste back.
    Go by the lines "expected type …, but this has type …" and "as printed, the two types differ only where …".
  - "what the two types compute to is not shown, because one could not be computed (…)": the brackets say why.
    Most often a side took more than 200,000 steps (a closed one may take more), or was too large.
    "neither could" says the same of both.
    Where every other line on the two sides shows nothing too, the message's own sentence comes before them, with the two types as they are written.
    To see what a type computes to, state it as a definition and run `antt nf` (§3).
  - "the first 4096 bytes of the two types are identical": they differ further on than AnTT reads them.
    For "expected type …, but this has type …" it reads up to 65,536 bytes of each. It reads the computed sides of `a ≟ b`, of values on a face and of indices as far.
    So "as printed" can tell a place that the quoted types do not reach.
    "… apart from levels that are not solved yet": `{0}` against `{?ℓ2}` is passed over.
  - "compared part by part, the two types first differ where one has … and the other has …", on the message's last line, or on its first where both types are long.
    It is what AnTT's own comparison found when it compared the two types once more.
    AnTT does that only where the clauses above show nothing or both types are long, and it may find nothing to say.
    It does so too where the two types agree for the 4,096 bytes that the message prints and "as printed" tells a place further on.
  - `…[+N bytes]` at the end, or before the `use` lines to paste: the message as a whole passed 4,096 bytes, and its last pieces are left out.
  - `…` at the end of a term that `omega` or `grind` lists with its value: the term passed 300 bytes. `antt report` has it whole.
  - `[cut: the text would exceed the display's cap]`: the printer stopped, at 4,096 bytes in a message and at 65,536 in a goal, and the rest of that term is left out.
  No flag shows more. In `antt report`, `related` may have the pair in which the two types differ (`only-difference`, or `refused-at`, the point at which the comparison failed).
- `unsolved ?k` means that nothing forces an implicit or a level.
  The indented `to decide it, write:` line shows what to write, `f {x = ▢}`.
  Where a line before the `to decide it, write:` line says to try another `?j`'s edit first, that one edit may be enough.
  "… under an elimination the solver does not invert": it stands under a function that computes, and several terms may fit, as in `_ && _` at `x && y`, or its cases were too dear to run.
  `length _` at `length xs` is solved.
  A note "`x` fits `_`" tells a guess with which a trial run got through, past holes and with other blanks guessed too: write it, if it is what you mean, or let `search` apply the lemma that you call.
  It can also stand beside a tactic that was refused for want of the blank.
- `ImplicitNotDetermined`: an implicit that no use can give (§4.3): name it, or make it explicit.
- `CannotInfer`: a λ with an untyped binder, a tuple or record, an `elim`, a tactic's call (not `rw` or `simp` with `at`), a numeral, a quoted text, a `_` or a hole where no type is expected.
  These are only checked (but `elim e as P [ … ]` states its type).
  Give the type by a typed `let` or a helper's signature.
- `ImplicitRequired`: an argument that you left out must be written, as an instance argument where no instance in scope fits or two do (§4.3): `f ⦃o = e⦄`.
- `Unsupported`: a form that AnTT refuses by design. Also a type under `φ ∨ ψ` in which a tactic's call gave terms that differ where the faces meet: write the term.
- `NotYetSupported`: a form that AnTT does not take there yet.
- `ExpectedFunctionType`, `ExpectedRecord`: a λ or tuple against a type of another form, or one that is still a metavariable (§6);
  or a projection the type does not have, since it is no record. A field that a record lacks is a `TypeMismatch` (§4.4).
- `BoundaryMismatch`: a path's `λ i. …` does not compute to the ends its type states.
- `Parse`, `Layout`: see below.
- `NotStructural`, `NotExactSplit`, `MissingCases`, `UnreachableClause`, `OverlappingClauses`: recursion and clauses (§4.5); `MissingCases` prints the clause to paste.
- `IndexEquationNotSolved`: in a match on a value of an indexed type, AnTT can neither solve nor refute an equation between a constructor's indices and the value's indices.
  When AnTT reports `IndexEquationNotSolved`, the match is refused whether that constructor's case is written or left out.
  The message for `IndexEquationNotSolved` says what to write instead.
  At an index that is a stuck call it says: make what the index names an argument, or write a variable `k` for it, with an equation `Id _ k (…)` as a further argument.
  At a native operation it says: write `suc n` for `n + 1`, or a variable `k` with a path `k ≡ …`.
- `Scope` is the error for a name that is not in scope.
  If a module named by one of the file's `use` lines has the name, the `Scope` message gives the `use` line to add.
  If only other modules of mounted libraries have it, and no name in scope is near, `antt check` gives up to three such lines.
  If a name that you write by a path, or on a `use` line, is private where you stand, the `Scope` message says to which module (§4.8). Of a bare name it does not.
- This entry covers the error `ConstructorOfWrongType` on `refl`, whose message calls it "a constructor of `Prim.Id`".
  The error happens when no `use` line brings in the path `refl`.
  Without such a `use` line, `refl` is the prelude's constructor of `Id`.
  To fix the error, add `refl` to the `use` line of `std.Path`.
- `DependsOnUnadmitted`: it uses something rejected or holed: fix that first.
- `ResourceLimit`: stopped at the step limit (§6), or, rarely, after going over the parts of very large terms too often (`--step-limit N` raises both limits).
  Or at the limit on a task's memory (`--memory-limit SIZE`), or out of stack.
- `ClauseNotConfirmed`: a clause does not hold by computation for what AnTT compiled from it. That is a defect in AnTT: report it with the file.
- `Internal`: a bug in AnTT, not in your text; write the body another way if you need it.

Three slips break more than the declaration you are editing, so fix them first.
A `Parse` error voids the whole file, and so does a `Layout` error.
When a `Parse` error occurs, nothing of the file is admitted.
When a `Parse` error occurs, no other error or goal of that file is printed (`stopped before the end of the file`).
Only one `Parse` error of a file is shown per run.
When a file has a `Parse` error, every module that uses the file reports it as broken.
A `mod` line with no file voids the file too (`Scope`), and so does a `use` of a library that is not there, or of a module that is private or broken.
A plain name on a `from` line that is not there or is private mostly does not, nor does a module that its parent's `mod` lines lack: only their users go unchecked.
They do on a `pub` or `unfoldable` line, and as an operator.
A declaration left with an `unsolved ?k` is not admitted, so its users get `DependsOnUnadmitted`; under `--allow-holes` they are checked, if `?k` is in its body.
The summary line counts it apart ("0 rejected, …, 1 with undetermined implicits"): go by the exit status, which is then 1.
Not so a `_`, an omitted implicit or an omitted level that only a hole's filling can decide.
An example is an implicit argument that stands in the hole's own type.
Such a `_`, implicit or level is listed under the hole's goal ("waits for this hole: …"); the parts of one record share a line.
In that case the declaration stands by its signature, but for an `abbrev` whose level is still open.

### 2.5 Keeping the output short; the exit status 0, 1, 2, 3

Everything a command prints stays in your context.
Two filters keep it short:

```
antt check … FILE 2>&1 | sed 's/  (computed: .*//; s/  (unfolded: .*//; s/  (normal form not shown: .*//' | awk '/^ *\(unfolded:$/{s=1;next} s&&/^      /{next} {s=0;print}'    # no second forms on a line, nor an unfolded form in lines; a goal laid out over lines stays, with the line under it
antt check … FILE 2>&1 | grep -v '^  '                                                  # one line per hole and error, and the summary
```

The second also hides a probe's verdict, which is indented, and all but the first line of a long error or note.
A declaration that is accepted is passed over in silence: read the counts on the last line, and the exit status.
The exit status: 0, accepted.
1, refused: something in the text is wrong or unfinished, and it is yours to mend.
2, antt was called incorrectly: a flag, a file that cannot be read or is no module.
3, AnTT could not tell: nothing was found wrong, and a limit was met (steps, memory, the stack) or AnTT itself has a bug.
A tactic that "broke off", or stopped at a limit of its own, gives 1.
For a limit of the run, the line after the summary names it and the flag that raises it (for the stack it names none); a proof that computes less, or is split, also helps.
Past `--process-memory SIZE` antt says so in one line and prints no summary.

More: `docs/tooling.md`; the flags and the cache, `docs/packaging.md`.

## 3. Finding a lemma, a name, a module: ripgrep, `antt info`, `antt type`, `antt nf`, `antt report`

There is no search by name: find a declaration with ripgrep (or `grep -R`) over the `src` folder of each library that `antt-project.json` names or mounts (DIR below).
A signature is `name : type`, or `name {ℓ} : type`, at the start of a line after its indentation and its marks, if it has any (`instance`, `pattern`, `unfoldable`, `abbrev`, `axiom`, `pub`).
So `rg -L -n '^\s*((instance|pattern|unfoldable|abbrev|axiom|pub) )*NAME( \{[^}]*\})? :' DIR` finds where NAME is declared.
The command `rg -L -n '^\s*((instance|pattern|unfoldable|abbrev|axiom|pub) )*\S*PIECE\S*( \{[^}]*\})? :' DIR` finds the names that hold a piece.
The command `rg -L -n '^\s*(pub )?(data|record) NAME( |$)' DIR` finds a data type or a record.
NAME is read as a regular expression: write `\` before each `+ * ? ^ $ | [ ]` in it (`◌\+◌`).
Constructors may share a line (`false true : Bool`), and a `ruleset` has no signature.
The ports spell Lean's names in AnTT's style (`primer.md` §4.8): `le_refl` stays, Lean's `length_drop` is `length-drop`, and Lean's `toList` is `to_list`.
A module is a file under its library's `src/` that a `mod` line names (§4.8), or a named block in such a file.
For example, the module `Nat.Find` is the file `port/collections/src/Nat/Find.antt`.
Another library names the module `Nat.Find` as `collections.Nat.Find`.
A name behind a module, `Or.inl`, is the `inl` of a file `Or.antt`, or of a block `mod Or where`, which declares it or passes it on.
If ripgrep finds a name below a private module (`mod Defs`, with no `pub`), import it from the file above, which passes it on with `pub from … use`.
When a declaration inside `mod _ (…) where` sections or named blocks, or under a file's `mod … where` line, is used from outside, it takes their explicit parameters first (§4.7).
So read upward from the signature of the declaration to the sections the declaration stands in.
Also read upward to the `open` lines of those sections.

- `antt info FILE:LINE:COL` says what stands at a position.
  In `antt info FILE:LINE:COL`, both the line and the column count from 1.
  In `antt info FILE:LINE:COL`, a column counts characters.
  At a hole, `antt info FILE:LINE:COL` shows the goal of the hole.
  At a name, `antt info FILE:LINE:COL` shows the type of the name at this use, with the section parameters shown.
  Each argument that you wrote stands for its binder: `lem : (n : ℕ) → P n` reads `ℕ → P k` in `lem k`. A constructor that heads an application has no such line.
  At a name, `antt info FILE:LINE:COL` also shows `defined at: PATH:LINE:COL`.
  `antt info FILE:LINE:COL-LINE:COL` shows the type of the term that stands from the first position up to the second, or else of the smallest term around it: `f a b` for `f a`.
  At a `_`, `antt info` also says what AnTT filled in for the `_`, as source text, or why it has no text.
  At the name or operator that heads an application, `antt info` also says what AnTT filled in for each omitted implicit argument, except one whose type is a record with no field, as `Unit` is.
  It says so as source text, or says why it has no text. One of over 4,096 bytes has none (`long`).
  At these places, `antt info` also lists the edits that write the texts in, and these edits are checked all together.
  `antt info FILE` does so for the whole file (`docs/tooling.md`, "What antt filled in").
  `antt tokens FILE` gives as JSON, for a program, what stands at each token that the editor colors in an edited declaration: its kind, its type, where it is defined.
- `antt type FILE NAME` prints the type of a definition or an axiom that FILE declares or reaches, and `antt nf FILE NAME` its normal form.
  For a data type, a record, a constructor, or a definition that is not admitted, both end with status 2: ask `antt info` at the name.
  Where something in the file was not admitted they point to `antt check`, which says why (a hole, a refusal, a limit, a parse error).
  NAME may also be any name that the end of FILE could use, such as an imported one, unless a `use` line passes it arguments.
  The type has the signature's braces, so it shows how the name is called: `(n : ℕ) → {m : ℕ} → n ≡ m → ℕ` is called `f n p`, or `f n {m = k} p`.
  The normal form has them too, `λ n {m} p. …`, so that it reads back at that type.
  It unfolds shut definitions too (not a native operation's lemmas, as `add.zero`): to read it back at a type that names one, paste it under an `unfolding` line.
  A computed proof can be very long, so a proof, of `m ≤ n` or of an equation in `ℕ` say, is left as the calls that give it: `(7, bound 3)` (`docs/tooling.md` says which types count).
  The paste may then want more names on its `unfolding` line. `antt nf --proofs` computes the proofs too.
  To see what a name of another module means, give its whole path: `antt nf FILE std.Path.sym`.
  One exception to the braces: both print for the end of the file. If the file declares or opens an operator `◌m◌` further down, no binder can be spelled `m` there.
  Then they write `{m' : ℕ}` and `λ n {m'} p. …`. The call still says `{m = k}`.
  A normal form shows what the kernel holds, so it shows a misreading of your text that changes the term; `antt type` of a theorem about the definition does not.
  A normal form never shows how a λ binder's annotation was read. In a definition's body the kernel holds the annotation to the function's domain when it admits the definition.
  The answer is alone on stdout.
  Of a normal form over 1 MiB, counting what a print leaves out, only a beginning is printed, with exit status 3; `antt nf --whole` prints all of it.
  When the answer, of a surface file, rests on more than this run's own work, a note on stderr comes first and says what the answer rests on.
  The note counts the axioms that the declaration is or rests on, accepted or not, and kernel items admitted on trust from the cache.
  It names no axiom: `antt print --standalone FILE NAME` shows them.
  The note can name native extensions that are enabled, either by `--allow-native-ext` or by the project file's `"native-extensions"`.
  The note can name modules whose elaboration came from the cache.
  Under `--no-cache`, with no extension enabled and no axiom, there is no such note.
  Both prints stand outside every section, where a name under a `mod _` block or a `mod … where` line takes that block's or line's parameters first (§4.7).
  A level parameter shows only as an argument, `item {ℓ}`.
  For most such names a second note on stderr says so, and says what to leave out if you paste the print inside those blocks.
  A definition below the block that names the block's items gets no note.
- `antt print FILE NAME` prints what the kernel holds for the declaration NAME, and `antt print FILE` for every declaration of FILE.
  It is written in the core text format (`.core.antt`; its grammar is the head of `crates/antt-text/src/lib.rs`).
  Every argument is written (but a point constructor stands without its type's levels and parameters), a clause is the eliminator that it was compiled to, and nothing is unfolded.
  A name is written whole and in quotes, `"std.Nat.◌+◌"`.
  The terms are printed from the kernel's tables alone, by the printer of core text (`crates/antt-text`).
  The elaborator's code only says which items NAME or FILE stands for, and gives the types of the `let`s in a long item (below).
  The check on that printer is that its text reads back: AnTT's tests print the whole of `lib` so, read the text again, and compare each item with the one that was printed.
  The kernel checks terms, and which term a text means is the elaborator's word. So this print is how you see what you have proved.
  Read the statement's print, and the print of each definition that it names. The proof needs no reading: the kernel has checked it.
  What to look for:
  - An eliminator is written `elim X {ℓ} p… P m₁ m₂ … e… x`: the data type's parameters, the motive, the methods, the indices, the scrutinee.
    There is one method for each constructor of `X`, in the order in which `X` declares them.
    The last arguments can be missing; the `elim` is then a function of them.
    A method takes the constructor's fields in their order, and right after each recursive field its induction hypothesis: for `node : T → A → T → T` it is `λ l h x r h'. …`.
  - The names of bound variables are hints that the elaborator chose, and the kernel goes by position. `λ b a. a` gives back its second argument, whatever the names suggest.
  - An abstract definition `f` is three items: `symbol "M.@{f}"`, the body as `"M.f.@unfolding"`, and a sealed constant.
    The functions of a `mutual` block share one symbol.
    `sealed "M.f" : Sub A [Υ "M.@{f}" ↦ "M.f.@unfolding"]` says that `f` is that body where the symbol holds.
  - What AnTT made beside the item is printed with it if it is named after it and the item mentions it: a `where` function `"M.f.@where.g"`, or a shared part `"M.f.@3"`.
    So is an item of a child module that is spelled like the definition, `"M.f.g"`, if the definition mentions it.
    A part of a name that begins with `@` is AnTT's own, and no text can write it.
    In a `mutual` block of functions the shared parts are named after the first function, so print the first function to see them.
    A later function's `where` function is in neither function's print: run `antt print FILE M.g.@where.h`.
    Any definition, data type, record or constructor that the print names, `antt print FILE THAT-NAME` prints, whichever module it is of: a constructor's name prints its data type.
    But THAT-NAME is read as FILE reads a path, so a mount or a block that is spelled like another library can lead to another item, with no note.
    So to audit a text that you did not write, print the theorem itself with `--standalone` (below), from inside its project, not a name or an axiom that is listed; or use `antt-core --show`.
    Read the project's mounts too, and go by `print`, not `type`: a mount may stand below a name of another library.
    Read its standard output alone (`2>/dev/null`): antt writes the names of folders as they are, and control characters in them can hide or forge lines.
  - Text that AnTT read, checked and left out of the term is not in the print: a λ binder's annotation in a declared type, an entry of a `simp` list that was not used.
  `antt print --standalone FILE [NAME]` also prints, first, everything that those items mention, directly or indirectly, in an order that turns on names and mentions alone.
  That text is a core file that checks with no elaborator: save it as `X.core.antt` and run `antt check X.core.antt`.
  An axiom in it wants `--allow-axioms` on that check, also where the project file accepts it.
  It is accepted by its name alone, a built-in one's too: read what it states, or use `antt-core`.
  A native literal is printed as `\nat 5`, `\string "x"`: a backslash, the extension's name, and the literal as the extension writes it.
  By itself `"x"` would be the name `x` in core text, and `0` an end of the interval.
  `antt check` binds no extension in a core file.
  So with a native extension enabled the standalone text may not check by itself, and a note on stderr says so.
  `antt-core` reads such literals, in a print made with no `--standalone` (`core-checker.md`).
  On stderr it says what the print rests on, as `antt type` does. Use `--no-cache` if the print is to rest on this run alone.
  An item that has more than 10,000 nodes when it is written out as a tree is printed with a `let` for each large part that it repeats, if that makes it much shorter.
  One that stays above 5,000,000, as a nest of constructors can, is not printed (exit status 3).
  If a declaration of FILE was refused, `antt print FILE` prints the rest, says so on stderr, and ends with the check's exit status.
  `antt print FILE NAME` for a NAME that is not there prints nothing and ends with that status too; for a NAME that is there it ends with status 0.
  Where all of FILE was admitted, a NAME that is not there ends with status 2.
- `antt nf --shared FILE NAME` is for a normal form that is too large to print as a tree and small as a graph.
  `antt nf --shared` prints closed first-order data as the text of a module.
  Closed first-order data means constructors of data types and native literals.
  The printed module defines `NAME` again, at its type, over definitions `NAME·K`.
  If `NAME` is an operator, the definitions are `shared·K` instead of `NAME·K`.
  These definitions keep the sharing that the value has in memory.
  Save the text as a module of the same project; `refl` between `NAME` and the printed `NAME` shows that it is the value.
  Anything but first-order data is refused, in words, and so is data of a type that is not `pub`.
  A line on stderr counts the definitions and the nodes (`docs/slow-checks/4-long-run.md`).
- `antt report [flags] FILE` is the check as one JSON document, with each declaration's cost (`docs/elaborator/s7-report-and-formatter.md` §7.1); `antt fmt FILE` formats in place.
