# AnTT's primer, the fine print of §4.9 and §4.10: the tactics `rw`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of`

The short form is `primer.md`, beside this page, under the same section numbers.
Read that first.
A tactic is a name that `Prim` exports, and its call is a term.
There is no language of proof scripts. A tactic acts as a term that takes the right shape wherever it is used.
We read that so: a call goes by its goal, its context and its list alone; it takes no names from a type's binders; and no state passes between calls.
Where AnTT departs from that today is listed in `elaborator/s4-bidirectional-rules.md`, at the head of §4.13.
Linear arithmetic over the native numbers is `omega`; there is no tactic `linarith`, `ring` or `decide` (`primer.md` §6.3).
`rg -n '^#' docs/primer-tactics.md` lists what is here.
The work of one call of any tactic but `hlevel`, `assumption` and `first_of` may take 10,000,000 steps; to elaborate the terms that you write inside the call is not counted.
Past that the call is refused, with exit status 1: "`search` broke off".
`steps n` at the end of the call sets another number: `omega h steps 20000000`, `rw e t steps 50000`.
For `grind` and `grind_qf` it sets the steps of one search, 4,000,000 by default, and only raises the 10,000,000.
A number over 32,000,000 counts as that (for those two, 12,800,000); below the default the call ends sooner, and `search` and those two search less.
It then also leaves out its *last tries*, those that come after all else and seldom serve. As a rule a lone call's refusal says so; that of a `first_of` may not.
With more steps than its default, a call first has its usual counts and 10,000,000 steps.
If that finds nothing, it is made once more, with its bounds raised in proportion, by 3.2 times at most; not a depth of lemmas, nor a `fits` or `parts` that you have changed.
If it is refused for another reason, it still has the last tries that it has at its default.
`rw`, `rw⁻¹` and `cc` are made once, on all the steps.
No higher `--step-limit` gives a call more steps; a lower one stops it sooner, with `ResourceLimit`.
Memory grows with the steps: `cc` and `omega` can pass 4 GiB at the most.
A call runs apart from its declaration: its work does not spend the declaration's step limit, and gains nothing from what the text beside it has computed.
(The calls of one `first_of` share what they compute.)
But where an instance takes a variable that the call cannot name, such as a hidden one, the call is made again, and the declaration pays for the run that was broken off.
To a call, `let h : T = ? in` binds a hypothesis `h`.
No tactic chooses a `_` or a left-out argument from outside its call, as `{n}` of `f` in `f (λ p. rw p)`: write the one that the refusal names.
(But the last term of `rw e t`, checked at what the call left, may solve one.)
Give the call less to do: list the lemma that is meant, state the step in between, or write the term.
A tactic computes the terms that it sees: beside a hypothesis on `count 50000000`, of a recursive `abbrev`, a call is refused once what it computes nests too deep.
(At a plain proposition, such as an order, `grind` and `grind_qf` put such a hypothesis off, and are refused only if the goal needs it.)
Keep the hypothesis out by `only`; or take `abbrev` off the function that the refusal names, and prove what you need as lemmas.
After such a refusal a `first_of` goes on; a call that runs out of the run's stack ("deep recursion") ends it.
AnTT's tests (`crates/antt/tests/primer.rs`) check the snippets and the errors named.

## 4.9 `rw`: rewrite the goal, or a hypothesis, by an equation (for `rewrite`, `subst`)

`rw` is a tactic, a name that `Prim` exports, and a call `rw e t` is a term, checked against the goal `G` it stands at.
With `e : a ≡ b`, every occurrence of `a` in `G` is replaced by `b`, and `t` must prove the result.
`rw e ?` shows the rewritten goal.
Leave `t` out where the result holds by reflexivity: `rw e` is `rw e refl`, and needs no `refl` in scope.
As an argument write it in parentheses: `f (rw e)`, `f (rw e) x`.
Name a lemma without its arguments: `rw zero-add t` finds them in the first part of the goal that fits the lemma's left side, under a λ too.
A lemma about any record `R`, such as `app R a (R.op a b) ≡ b`, fits where `R` is an `abbrev` for a record value and `R.op` has computed, if the part shows `R` itself.
Write them when you want another part.
A recursive call that a fired clause left (`sub n k`, from `sub (suc n) (suc k)`) is printed as a call and is none: `rw` and `simp` fit a lemma to it if nothing else fits.
`search` and `cc` take it only where they would refuse, `omega` at once; `grw` takes the call as it is written first.
All but `omega` take a lemma on `f x ∷ map f l` the same way: `f x` does not say what `f` is, and `map f l` does.
A lemma on `take (suc n) m` can miss the `take 2 l` that a clause has left, and `rw` may take a later place (a known fault): write its arguments, `rw (e, lemma 1 l)`.
Several at once: `rw (e₁, ← e₂, g) t` applies `e₁`, then `e₂` right to left, each once.
`rw⁻¹ L t` takes every equation of `L` the other way.
An entry that is no equation, like `g`, fills an argument that the goal cannot show: a side condition, or a law record.
A listed equation with no arguments can fill one too, and is then not applied.
A side condition that you leave off, `0 < m` or `a ≢ 𝟘`, need not be listed if a hypothesis proves it: `rw` looks for it among the hypotheses, as `simp` does.
That holds for an argument past the end of what you wrote, on which nothing else in the equation depends.
If a lemma proves it and no hypothesis does, list the lemma by its name: `rw (l, zero-lt-suc)`.
A listed function is a rule for that search, and its own premises are looked for in turn.
Not one that ends in a path, which is the next equation: give it its arguments, or call `simp`.
A note names one that was not needed, unless it unfolds there, as an `abbrev` does.
A `_` that you write is not looked for: the goal or the list must settle it.
A level that the equation leaves open is read off the first place that fits; if only a premise is left off, write the level, or list a term that tells it.
With no argument left off that is a last try.
A field of a record proves no side condition until it is listed, `rw (l, r.lt)`.
A call inside an equation of `rw`'s list waits for the match: Lean's `rw [l (by omega)]` is `rw (l omega)`. The first instance of `l` tells it its goal.
Where it is refused as not determined, and in the lists of the other tactics, `cc` too, write `l`'s arguments, or `let h : a < n = omega in simp l`.
A λ as an entry has typed binders, and a pair is bound by a `let` first: `((a, b))` is the list of two.
Beneath a stuck `tcoe`, as in `subst W p (g a)` at an indexed `W`, where `g` isn't a constructor, `rw` and `simp` are mostly refused (`NotYetSupported`): write the family, with `subst` or `ap`.
Under `fcoe` they may find no argument of a lemma: write it.
To leave a premise for later write a hole, `rw (l n ?) ?`, or bind one first, `let h : 0 < n = ? in …`, which serves the other tactics too.
`rw L at h` is the term `h` with its type rewritten.
`h` is a hypothesis, or any other term whose type AnTT can infer, such as an application `(f n)`.
`rw L t` itself rewrites only the goal, never the context.
Both forms spare you a `subst` whose family you would copy from the goal by hand.
Where the GOAL holds what is to go, write `rw e t` for `subst (λ x. …) (sym e) t`.
Where the type of the TERM in hand holds it, write `rw e at t` for `subst (λ x. …) e t`.
(There `rw (← e) t` looks for `e`'s right side in the goal: a variable such as `n` is rewritten everywhere, and with the argument left out the call is refused.)
`rw e at t` asks nothing of the goal, so it also serves where the goal is not yet determined.
As terms, `rw e t` is `subst⁻¹ P e t`, which does not convert with `subst P (sym e) t`, and `rw e at t` and `rw (← e) t` are `subst P e t`.
Occurrences are found up to computation, all at once.
They are looked for in the goal as it computes.
So a term that the printed goal shows may have computed away.
An example is `z ∈ op a b`, where `◌∈◌` unfolds to projections of the pair that `op a b` computes to.
When a term in the printed goal has computed away, write the family yourself, as in `subst (λ x. …) (sym e) t`.
Or carry the proof the other way, `rw (← e) at t`, if the type of `t` shows the right side of `e`.
Definitions that unfold there (§4.11) are opened on the way; but a call of which no clause has fired stays a call and shows only its arguments.
What its clauses build of them is not shown: with `f a zero = a + 1`, `rw e` finds no `a + 1` in `f a m`.
So too at the recursive call that a clause leaves: `length (x ∷ l)` is read as `suc (length l)`, and `rw e` takes `a + suc m` to `b + suc m`.
One that has computed is opened; but one that is stuck again or still a function (`p ∙ q`) stays shut if the term, spelled as in the equation, is in its arguments alone.
That holds for a variable or a call that waits. A constructor or numeral may have been taken apart by a call that has computed: there use `ap`.
`subst P p u` is opened: after a rewrite in `p` or `u` the goal shows its `coe`, so write the family, as in `rw (h, subst_refl P)`.
With `g n m = elim (n + m) […]`, `rw e` finds `a + b` in `g a b`.
Name the definition in the list, `rw (e, g) t`, to open its calls at once, and to look into the clauses of one that waits; that opens nothing where `g` does not unfold.
A lemma's blanks are found at the outermost call as written.
With `go-eq : (r : List ℕ) (a : ℕ) → go r a ≡ a + sum r`, bare `go-eq` fits `go (x ∷ l) 0`.
For the `go l (0 + x)` that it computes to, write the argument: `rw (go-eq l)`.
`rw` looks inside a variable or a stuck call of a record type: by `e : p.x ≡ k` it takes `f p` to `f record {x = k; y = p.y}`. `simp` leaves `p` whole.
So at `Inv p p.x` it refuses `rw e t` with `t : Inv p k`: write `rw e (rw e at t)`, or `simp e t`.
If the record cannot be rebuilt so and nothing else is left to rewrite, `rw` opens every call that takes it whole and unfolds there; failing that it leaves records whole.
The type of another term may tie an occurrence to the old term, as `d : D n` ties the `n` of `Q n d`.
`rw` leaves such an occurrence, rewrites the rest, and says so in a note; it refuses if none is left to rewrite, or if finding them takes too long.
Before they refuse so, `rw` and `simp` keep each call as written, rewrite in its arguments, and say so in a note.
The refusals of `rw` (`RewriteNoOccurrence` and the like) say what was looked for and what to try.

```antt
t1 : (n : ℕ) → suc (zero + n) ≡ suc n
t1 n = rw zero-add refl

t2 : (n m : ℕ) → n ≡ m → suc m ≡ suc n
t2 n m p = rw (← p)

t3 : (P : ℕ → Type 0) (n : ℕ) → P (zero + n) → P n
t3 P n h = rw zero-add at h

-- for `subst (λ x. P x) (sym (zero-add n)) t`
in_the_goal : (P : ℕ → Type 0) (n : ℕ) → P n → P (zero + n)
in_the_goal P n t = rw zero-add t

-- for `subst (λ x. P x) (zero-add n) (f n)`
in_the_term : (P : ℕ → Type 0) (f : (m : ℕ) → P (zero + m)) (n : ℕ) → P n
in_the_term P f n = rw zero-add at (f n)
```

## 4.10 `simp`, `ruleset`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of`

### `simp L t`: rewrite by all the equations of a list, until none fits

`simp L t` rewrites the goal by all the equations of the list `L`, wherever one fits, again and again until none fits; `t` must prove what is left.
A path between types is not applied where the goal is that type, or holds it under `→` or `×`: there write `rw`.
A call that is applied further, `f k` in `f k x`, is rewritten only if nothing else is, or if a bare `simp L` would fail; not where `f k x` computes, nor if such steps go on and on: there write `rw`.
Use it when you know which lemmas a step needs and do not want to work out their order, their arguments or how often each applies.
`rw` applies each equation once, in the order written, at one instance.
`simp` goes from the innermost place outward, and takes the first equation that fits: unmarked ones in the list's order, then those marked `←`, then `↔`.
After an inner step a marked one may come first.
An equation fits up to computing: at `P ([] ++ [])` one on `P (l ++ l')` fits, and so does one on `P []`.
Where two fit, list first the one that leaves the simpler goal.
A lemma that shows an argument only under a λ, `→` or `×` comes after the others that fit. To have it first, write that argument, `simp (l x, L) t`, or call it alone.
`simp L ?` shows what is left, with definitions opened on the way to what was rewritten; `x ≡ y` may be shown as `Path A x y`.
Where that is `x ≡ x`, leave `t` out: `simp L` closes what is left by reflexivity, and says what is left if it does not hold so.
As a last try it closes a goal in which nothing fits too, if `refl` does, and what is left as `Unit` or a record of such.
As a rule it does neither after a search was cut short or two instances fitted.
Nor does it take `refl` at a path that may be a loop: in a universe, or in a type such as the circle (not in a quotient or another truncation).
Nothing else is closed for you.
Beside an `↔` entry, a listed lemma that ends in no path rewrites each instance of its statement to `Unit`.
Not one whose statement applies a function argument under a binder, as `∥ ((x : A) × f x ≡ f a) ∥₁` does: write that argument, `simp (L, lemma f)`. If it is the goal, `search lemma` serves.
The list `L` is `rw`'s list.
The list can hold lemmas by their bare names.
The list can hold `← e`, if `e` ends in `≡` or `↔`.
The list can hold local equations.
The list can hold entries that fill an argument that the goal does not show.
A listed term of a declared record type, also from a set, ties a lemma to that term: beside `pos_one : Pos 1`, `g_eq : Pos n → g n ≡ n` rewrites `g 1` alone.
List `h : Pos n` too; if the goal binds `h`, or a listed lemma proves it, write `simp (g_eq pos_one, g_eq)`.
A lemma's `⦃x⦄` that the place does not show is a listed term of its type, or else is looked up.
It is not looked up to fit what an instance unfolds to at a proof of a negation, at `Unit`, a type with no index and no constructor in its whole block or a record of such.
There another place, or another value, may be taken.
(`refl` mostly closes such a goal.)
So in `search`, and in `rw` where the entry leaves its type open or stops at an explicit argument before it.
`cc`, `omega`, `grw`, `grind` and `grind_qf` look it up too. None takes a listed term over an instance that fits: write it in its place, `lemma a ⦃x = t⦄`.
`simp` does not look it up for a call that has no explicit argument yet and lacks one in `⦃ ⦄`.
If the goal reaches the instance by another road (`∣ a * b ∣` at `ℝ`, a sum's `+` under its λ), `simp` and `rw` find it in a last try.
If other entries rewrite and `simp` has a last term or `at h`, write an argument that tells the lemma's type, `abs-mul x _`: blanks alone tell none.
So too if the lemma's side shows the instance only under `¬`, `→` or `×`: `not-le {a = x}`.
Where what you wrote tells its type, as in `lemma a`, it is looked up as in any term, or the entry is refused; so too by `rw` and `cc` at the first arguments of a bare `lemma`.
To take it from the goal, write `⦃x = _⦄`; `rw`, `simp`, `search` and `grind` then take a listed term too. For `grind_qf` and `assumption` write the term.
So with `if_pos : {p : Type 0} ⦃h : Dec p⦄ → p → …` write `rw (if_pos ⦃h = _⦄ hp)`, unless the instance that fits is the goal's.
`simp`, `search` and `grind` still match one that comes after `a`, and `rw`, `grw` and `omega` one behind an explicit argument that you leave off.
`omega` and `grw` also match those of a declaration's bare name.
For `hlevel` and `assumption` write the term, `lemma a ⦃x = t⦄`: they do not look up a `⦃x⦄` that comes after what you wrote.
If no instance fits and nothing depends on `x`, `simp`, `search`, `grind`, `grind_qf`, `omega` and, behind an explicit argument that you leave off, `rw` also take an unlisted hypothesis of its type.
(At an `instance abbrev` whose fields have computed, `search`, `simp`, `rw`, `omega`, `grind` and `cc` go by the types of the terms in the goal.)
One such entry is a side condition's proof, such as `h`.
A side condition's proof can also be a function such as `hf : Injective f`; `rw` takes it unlisted, since in the list it would be an equation.
Another such entry is a law record.
Another such entry is a decision procedure `dec`; where the equation's other side names a declared one, write it as the argument, `simp (l dec) t`.
A lemma may be given its first arguments only, and a record's field may be listed, `simp (lemma x, L.law)`: the arguments after those, implicit or not, are found for each instance.
(So are one that comes before a written one and a level that the entry's type names.)
A level that a lemma names only in joins, as `κ` in `ℓ ⊔ κ` where `ℓ` is found, is tried at 0 if that fits, and else at the level of the whole join.
An argument that the lemma's side shows only under a λ (`b` in `λ x. … b x …`) is found too; at `b (suc x)`, `b x x` or `b a` write it, `simp (lemma s a b) t`.
Both match a function up to η: a lemma about `F op` fits at `F (λ a b. op a b)`; one about `F (λ x. g (f x))` does not fit at `F g` (with a `_` that you write under that λ it may).
So too a record: one about `g (x, y)` fits at `g p`.
`simp (fun_ext h)` does not fit a bare `f`: bind it first, `let e : f ≡ g = fun_ext h in simp e`, or call `rw`.
It rewrites under binders too (`λ n. n + zero`), which `rw` does not where the instance names the bound variable.
`rw` rewrites in the cases of a stuck `elim`, and `simp` only where its own rounds fail: with `add n (suc m) = suc (add n m)`, `rw p` finds `a` in `add a (suc m)`.
Once `simp L t` has rewritten something else it stops before such places, and before calls that are applied further.
`simp L (simp L t)` and `simp L at (simp L at h)` go on there, and so does `simp L`.
`simp` goes through all that an instance at a closed type (a dictionary at `ℝ`, a library's `volume`) unfolds to, so beside a large one a call on a small goal may run out of steps.
Such an instance is cheaper for all tactics if its laws are constants of their own, and its large data stands behind names.
Past 100,000 steps `simp L` with no last term at first looks nothing up inside an argument in `⦃ ⦄`; if that does not close the goal, it begins anew.
It does not do so under a `steps n` below nine tenths of the default.
A side condition is also proved by `refl` where it computes, by `simp` itself with the same list, and by a hypothesis of its type, listed or not.
One that is no equation, like `k ≤ suc k`, is searched for: list the lemmas that prove it (`le_step`, `le_refl`), or a set that holds them, and `simp` applies them backward.
That goes three deep at most, and 200 lemmas in all.
Commutativity is safe in the list: it is applied only where it makes the term smaller, so with associativity and left-commutativity both sides of an equation are sorted alike.
But a recursive call that a clause has left, once the goal has computed, ranks otherwise than the same call written out: there leave out the commuting lemmas, or state the clause's equation.
Three kinds of loop are refused after a few rounds, and the refusal names the equations.
The first kind of loop is an equation that puts back the very term that it rewrote, three rounds running (eight, where it fits last of all).
Examples of the first kind are `g x ≡ g (g x)` and `← (zero-add x)`.
The equation `← (zero-add x)` turns `x` into `0 + x`.
The second kind of loop is a set of equations that undo one another within eight rounds.
The third kind is an equation whose result always holds an instance of what it rewrites, `f x ≡ g (f (h x))`, applied to its own result eight rounds running.
The first and the third are rules of thumb, and may refuse a list that would have come to rest.
Take the named equation out of the list and, if the proof needs it, apply it by hand.
(`rw` rewrites every instance at once, which may not be what the proof wants.)
Any other that goes on being applied to its own result, such as one with a side condition or `f x ≡ pred (f (suc x))`, goes on until the call breaks off (the head of this page).
The refusal names the equations of the last round.
Take such an equation out, and apply it by hand.
`simp L at h` is the term `h` with its type rewritten; as for `rw`, `h` may be an application in parentheses, and the form asks nothing of the goal.
Where the goal and the proof inside state one thing in two ways, rewrite both: `simp L (simp L at h)`.

### `simp` and the native numbers: numerals, `toward_suc`, `toward_numerals`, `unary_clauses`

With the native numbers (`"native-extensions": ["nat"]`) a numeral is a single term.
`simp` does not read `5` as `suc 4`, so `add-suc : n + suc m ≡ suc (n + m)` is never applied at `x + 5`: round after round it would take the numeral apart.
The refusal, or the note on equations that were never applied, says which equation this kept out.
`rw add-suc` does read `5` so, once for each use.
So does a lemma that proves a side condition of `rw` or `simp`: `zero-lt-suc` proves `0 < 7`.
`native.Numerals` (in `lib/native`) has the laws for small numerals, `add-one : n + 1 ≡ suc n` up to `add_eight`, and `sub-one`, and three sets for `simp`.
`simp toward_suc t` takes `n + 1` to `suc n`, and so on up to `n + 8`: each numeral has a law of its own.
`simp toward_numerals t` takes `suc n` to `n + 1` and brackets sums to the right, so numerals at the right end add up: `suc (suc (n + 3))` becomes `n + 5`.
It can make a goal harder: a proof or lemma stated with `suc` no longer fits it, and a function that matches on `suc` does not compute at `n + 1`.
Those two undo one another: list one, never both (`simp` refuses the pair at `n + k` and at `suc n`).
The third, `unary_clauses`, holds `toward_suc` and the other clauses by which `+`, `-`, `*`, `^`, `min` and `max` compute over unary numbers (`add-suc`, `sub-zero`, `mul-suc`, `pow-suc`, …).
A native operation computes only at literals, so `a + suc n` is stuck.
Where a proof is refused for that, `simp unary_clauses t` rewrites the goal as it used to compute, and `simp unary_clauses at h` the type of `h`.
`a + 9` stays, since the laws end at 8, and so do `2 + a` and `a * 2`.
The set's laws of `+`, `-` and `*` go by the second argument. For the first, list `zero-add`, `one-add`, `suc-add`, `zero-sub`, `zero-mul`, `one-mul` or `suc-mul` beside it.
Like `toward_numerals`, `toward_suc` and `unary_clauses` can make a goal harder.
They rewrite every `a + 2` that they meet, so a proof stated with `a + 2` no longer fits the goal.
Then rewrite the proof too: `simp unary_clauses (simp unary_clauses at h)`.

### Which equations a `simp` used; `ruleset`, a named list

A note on the declaration names the equations that were never applied, so you can shorten the list.
A call may serve several cases: a note about only some of them says so. Keep an entry that any case uses.
A set counts there as one entry. It is named if it has equations and none was applied, no lemma of it proved a side condition or filled an argument, and none of its definitions unfolds here.
To see which members of a set a call used, ask `antt info FILE:LINE:COL` at the word `simp`.
The command `antt info FILE:LINE:COL` prints the entries that the call used, in the list's order, and the listed definitions that unfold there.
In the printed entries, a set's members stand in the set's place.
The command prints these entries as a list to write instead, such as `(zero-add, ← lemma, h)`.
(It is not run.
A member is shown by the name that your file has for it, else by its whole path, as it is where a variable hides the name.
If a `use` line applies a lemma's module, the path comes with those arguments, instances too, if they are short and can be written there: `c.M.lemma {ℓ}`.
Inside a `mod _` block that declares it a list reads such a path as a term, and opens no definition by it.
A call that serves several cases, as in a catch-all clause, may show a list for each, with `∣` between them: keep the entries of all.)
A list that you use often can be named, at the top level of a file or of a `mod` block: `ruleset nat_laws = (zero-add, add_assoc, ← lemma, other_laws)`.
Its entries are bare names of declared lemmas or constructors (perhaps marked `←`), of definitions to open, or of other sets.
A set is its list and nothing more.
A call with the name of a set in its list does what the same call does with the set's entries written there.
This holds in any tactic.
So `omega`, `grind` and `grind_qf`, which refuse an entry marked `←`, refuse a set that holds one.
Nothing is asked of a lemma where the set is declared.
So a lemma that `simp` cannot take is met only at the call.
There it is passed over, with a note only if the list writes it, or refused if it is marked `←`, has a level of its own, or the list holds no equation.
A `use` line brings the name in like any other, and it stands beside your own entries: `simp (nat_laws, h) t`.
A `pub` set lists only `pub` names.
In a named block it is refused where parameters stand, those of the file's own line too, and so is any set in a `mod _` there: declare it further out.

```antt
t4 : (f : ℕ → ℕ) (n : ℕ) → f (zero + (zero + n)) ≡ f n
t4 f n = simp zero-add

t5 : (P : (ℕ → ℕ) → Type 0) → P (λ n. n) → P λ n. zero + n
t5 P h = simp zero-add h
```

### `simp` with a lemma that states `A ↔ B`

A lemma that states `A ↔ B` goes into the list too; `rw` does not rewrite by one.
(`A ↔ B` is the pair of functions `(A → B) × (B → A)`, and any entry that ends in such a pair counts.)
The bare name of a `where` function `l` that takes arguments does not: give it one, `l _` or `l {k = _}` (a known fault).
`simp` puts `B` for an instance of `A`, and `← e` puts `A` for `B`.
It does so at the goal itself and wherever `→`, `(x : A) →`, `×`, `¬` and `↔` lead from there.
In an argument of anything else (`∥ A ∥₁`, `Dec A`, `F A`) it does so only if the list holds a congruence `(X ↔ Y) → (F X ↔ F Y)`.
`std.Logic.Iff` has those for `∥◌∥₁`, `Dec` and `∨₁`: `Iff.trunc`, `Iff.dec` and `Iff.or`.
It does not in a domain or a field that something after it mentions.
The rest is as for an equation: arguments are found, side conditions are proved, `simp L at h` rewrites the type of `h`.
A goal `A ↔ B` whose two sides come to one type is closed by `simp L Iff.rfl` (after `use std.Logic.Iff`).
Not if an entry that rewrites an implication, as `(A × B → C) ↔ (A → B → C)` does, fits one of the goal's halves, `A → B` and `B → A`.
Then list a lemma `(A ↔ A) ↔ Unit {0}` and call `simp L` with no last term; if that fails too, write `simp L search`.

```antt
t5_iff : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n)
    → ((n : ℕ) → Q n → Q (suc n))
    → (n : ℕ) → P n
    → P (suc n)
t5_iff P Q e h = simp e h
```

### `search L`: prove the goal by applying lemmas backward

`search L` proves the goal outright, by applying lemmas backward: the hypotheses, the lemmas of `L` and the members of the sets that it names, their premises proved in turn, at most five deep.
It has a second bound: a search stops after 1,000 lemmas have fitted (a way to a middle term counts ten). A refusal says which of the two it met.
A call sets either after its list, in any order: `search L depth 7`, `search L fits 2000 depth 7`, `search depth 7`.
A third bound, `parts n`, is for a goal that is a record or a pair and that nothing else proves: how many levels of its parts are then searched for by themselves. `parts 0` spares that search.
That search is made only if no field's type depends on an earlier field.
A fourth, `steps n`, sets what the call's own work may take (not the terms written in it), in place of 10,000,000.
Past it the call is refused; a lower `n` can change the proof.
It also shrinks the later searches of a `grind` that `search` calls, so a cap far above what the proof takes can lose it.
The count is AnTT's own and moves with its evaluator, so a number close to a proof's cost can fail after an upgrade.
`depth`, `fits`, `parts` and `steps` are words only there (`steps` also at the end of the other tactics' calls), with a numeral after them. A lemma may have such a name.
The word is refused if it is also a part of an operator in scope, or, after `at h`, a name: to mean that, put the call in parentheses; to mean the option, rename the other.
A deep search often wants both: 60 steps by a lemma of two premises, each found by a lemma, meet the 1,000 at `depth 61`.
They are found at `depth 61 fits 2000`, or `fits 4000` where the premise that recurs comes second.
`fits` below 1,000 also lowers in proportion, to a tenth at most, the steps of the later searches, the parts and `omega`, and what is yielded forward: `fits 500` has half of each.
For a fact about each row of a long written list call `hlevel (nil, cons, lemma)`, which has no depth: `search` can break off from some 2,500 rows.
A very large bound can spend the call's 10,000,000 steps before the later searches begin, and so lose a proof that the default finds.
At `depth 0` no lemma is applied, unless the list has `arith`.
A lemma that ends in a variable of its own, as `{P : Type 0} → … → P` does, is never applied: apply it by hand.
It enters a function type, but not `(i : 𝕀) → A`, and it closes a goal by a listed term, `refl` or a hypothesis, in that order.
A hypothesis counts whether or not it is listed, unless the call begins with `only` (under `omega`, below).
The hypotheses, here and for `simp`'s side conditions, are the variables that you could write where the call stands.
In a `do` block the result of a nested `(← a)` above is one too.
While its goal is not yet known, a call waits for it, to the end of the clause's right side at most: `(_, omega, refl)` is fine.
A call waits so in the last argument of `rw` and `simp` too.
In an entry of `rw`'s list it waits for what the match finds; in another tactic's list, `cc`'s too, it is refused: write the term there.
A `_` in an entry, `law a _ h`, is an argument that the tactic looks for; `grind_qf` and `assumption` do not look.
A premise is another matter: for `law a b _`, `cc`, `grw` and `assumption` want the proof written, and the others, `grind_qf` too, look for one.
`rw` takes it from its list alone; leave the premise off, `law a b`, and it looks among the hypotheses too.
A `_` under a λ of the entry is refused, unless `rw` or `cc` find it in the side that they seek; so is one in an entry that holds an `unfold … in` or a hole, but for `rw`: write the term.
So is one under a face that the entry itself writes, unless that face holds already.
At the argument on which a recursive call recurs, or before it where no other call changes the argument, only `rw` and `cc` look for a `_`, and not always: `cc` takes one instance.
Where it is refused, write the term.
While the type of a hypothesis is not yet known, `search`, `omega`, `cc` and `grind` wait, wherever they stand.
In `k (λ h. search) p`, where `p` decides the type of `h`, the call is made once `p` is read.
So do the other tactics: `k (λ h. rw (law, h)) p` is fine, and any hypothesis may prove a side condition of `rw` or `simp`.
They do not wait for the value of a `let y : P = _`, and cannot use `y` while it is open: write that value.
If the type is still open when the clause's right side ends, the call is refused, and names the blank to write.
Only `rw`, `simp`, `cc`, `omega` and `hlevel`, at a goal that is a statement, go by what is known.
A note names the hypotheses that were open (the first four).
At a path, after `at`, and where the goal may hold a value, `rw` and `simp` then take no side condition from the hypotheses: list it, or write the blank.
`simp` at a goal is refused if an entry holds a blank from outside its list, and so is `rw … at h` or `simp … at h` if `h` is a value.
Such a call comes after all other text that may still tell that type; if several such calls wait on one another, the first is refused: write the blank that it names.
Inside another call's list it is refused if what is open is a `_` of that list: write it.
So write the witness in `(w, grw L t)`, and the type of a binder that a call has to see.
With the type written out the call might find another proof: if the hypothesis is meant to serve, annotate its binder, `λ (h : T). …`.
In a signature, a `data` or `record` declaration, a `mod` or `open` line, and an `abbrev` or `unfoldable` body, a call waits until its goal and all variables around it are known.
If something is still open at the end, it is refused: write the blank that it names.
Not so in the `where` block of a plain definition, which goes by the rule above, or in a body that still has a hole: there the call is made, with a note.
The hypotheses are taken with the last bound first.
A variable bound as `_` is not one of the hypotheses.
An implicit argument that you have not bound is not one of the hypotheses, unless it stands in the part of the goal that the call enters (a known fault).
An instance argument, `⦃m : C⦄`, is one even so, here and for `assumption`, `omega`, `grind`, `grind_qf`, `cc`, `hlevel` and `simp`'s side conditions.
The variable that an enclosing `elim` matches is not one of the hypotheses, unless the motive of that `elim` is written with `as`.
A clause's induction hypothesis is not one of the hypotheses.
So `search` writes no recursive call: write `f n` yourself.
A `where`-bound function is no variable, and no hypothesis: write it by name too.
Where all that finds no proof, the fields of a hypothesis or of a listed term that is a record or a pair are tried too, after the hypotheses, and their fields: `c.before.inv`, `h.0`.
That goes as far as 64 deep and 128 records, and 128 more with labels and no name; `Unit`, `Lift` and their like are not counted. It skips a field that is private to another module.
Privacy binds what a text writes: by other roads a tactic's term can still hold such a field.
A field that its record opens, `open p use *`, counts as part of that record; if the bound is met, what is near gets as many again.
It enters no other field that is a declared record with a type or a family of types in it, such as a model with its laws: list the fact in it, `search (g.model.small)`.
A field `ℕ → ℝ` counts as a family, and one of type `ℝ` does not.
A field closes a goal of its own type. One that is a function is not applied as a lemma: for that, list it, `search (c.before.up)`.
It breaks off after 1,000,000 steps, and says so: to see what a field says may take much computing.
The count is read between fields: one field that computes very long runs on, and ends the call with "`search` broke off".
It cannot look behind a definition that does not unfold where the call stands: the refusal names that definition.
"Last bound" goes by the places in your text.
A goal may list its context in another order than the places in your text.
For example, take `f : (n : ℕ) → ℕ → Fin n → ℕ` with `f n q fz = q` and `f n q (fs {n = m} i) = ?`.
In this example, the goal lists `m`, `q`, `i`, then `n ≔ suc m`.
In this example, `search` tries `m` before `q`.
It rewrites only in a late search, which is described below.
A listed term of a record type fills a lemma's argument of that type, and as a rule the lemma is then taken at such terms alone.
To keep the lemma whole, leave the term out of the list, and bind it by `let` if it is no hypothesis.
A lemma on `suc n` fits a native numeral in a later attempt, which uses no hypothesis's fields and rewrites nothing: `Q 7` follows from `(n : ℕ) → Q (suc n)`.
In another such try `refl` settles an argument: `never : (x : A) → C s ≡ C x → ⊥` is taken at `s`, and `(x : A) × (f s ≡ x)` is proved.
An argument of a lemma that its conclusion does not show and on which a premise depends (transitivity's middle term) is taken from a hypothesis or a listed term that proves a premise which shows it.
A listed lemma counts as such a term if it takes no argument and has no level parameter of its own.
If what proves the first such premise leads nowhere, the later premises that show the argument are looked to in their turn, in a late search of its own.
Until it is known no lemma is tried at such a premise, and all this is done only when a search without it has found nothing.
A level that only a premise or the type of such an argument shows, by itself and under no binder, is taken in the same way; else write it, `lemma {1}`.
A lemma about a λ over its own `f`, `P (λ x. sin (f x))`, fits a goal `P sin` only in the last try, and not under `steps n` below the default.
At data, in a signature or an `abbrev`, for a variable or a field, and where the proof needs fields or `omega`, write `P (λ y. sin y)`.
An argument that a lemma's conclusion shows only under a binder, like `n` in `Good (λ w. p n (f w))`, is read when every search before it has found nothing.
So is a level that only the type of such an argument tells: `ℓ'` of `→_prop : {A : Type ℓ} {B : Type ℓ'} → IsProp B → IsProp (A → B)`.
That search breaks off after 1,000,000 steps, and says so.
If it ran out of `fits` or steps at the call's own goal, having fitted one lemma to a type like `IsProp T` both whole and inside, it is made once more, in a later attempt, without the second fit.
As a last try, such an argument is read behind a premise in `⦃ ⦄` too, if the look-up finds that.
After that it is read behind any premise, an instance is looked up there, and `g (f x)`, `(f x).0` and `f x i` fit `F (x + 1)`, `(F x).0` and `F x 0` where `F` does not unfold.
That is one search, not at data, but for families with indices and types that don't unfold, and as a rule none in a signature, a type or an `abbrev`; the refusal then says so.
A law does not fit so where one of its types is a proposition, `Unit` too: apply it by hand.
A refusal may name the depth or count at which that search stopped.
A field of a hypothesis or of a listed term that is a record settles a lemma's middle term too, in a search that is made after those.
Then a goal or a premise that is a record or a pair is proved by its fields, each in the same way, one lemma lower: `(a ≤ b) × (b ≤ c)` from `p` and `q`.
That is done only when every search before it has found nothing, so a hypothesis or a lemma that proves the record whole goes first.
It breaks off after 1,000,000 steps, and says so; and it is not made where the search with the fields has broken off.
A field on which a later field's type depends is taken as a lemma's middle term is: `(n : ℕ) × P n` is proved from `h : P k`, and nothing is guessed for `n`.
A record with a field that is private to another module is not proved so: you could not write its value either.
Where the goal itself is a record, a refusal names the fields of which no proof was found: `.hi`, `.1`.
`simp`'s side conditions are not proved so.
A listed lemma with one premise that shows all its other arguments, such as `and_l : (a b : Bool) → T (a && b) → T a`, is also run forward.
So is, as a last try, one whose other premises stand in `⦃ ⦄`, if they are listed or the look-up finds them.
It is applied to each hypothesis, listed term and field that its premise fits, and to what that yields: so `search (and_l, and_r)` proves `T a` from `T (a && b && c && d)`.
That is a late search of its own. The walk yields at most 64 facts, at most `depth` lemmas deep, and the search after it has its own `depth`.
A fact so made is as a rule left out, at every goal, once matching or comparing it takes over 50,000 steps, as a list of `2 ^ 63` elements would: to keep it, write the lemma applied in the list.
Only what is bound where the call stands is run forward: bind the hypothesis, `f t = search L`, rather than leave the `→` to `search`.
In the last search but one a path between two applications of one constructor is proved by its arguments' paths: `Cold (back s) ≡ Cold s` from `back_is : (n : ℕ) → back n ≡ n`.
Not where a later argument's type depends on an argument that differs. Each constructor counts as one lemma toward `depth`.
A numeral of the native `ℕ` counts as an application of `suc`: `suc a ≡ 5` follows from `a ≡ 4`.
After those, a goal or a premise that nothing else proves is rewritten by the equations of the list, and what is left is proved in the same way.
With `back_is : (s : St) → back s ≡ s`, `search back_is` proves `(back record {x = 7; k = k}).x ≡ 7`, and `search (back_is, le_refl)` proves `Le (back s).x s.x`.
The equations are the entries whose types end in a path `a ≡ b`: lemmas, a set's members, listed hypotheses.
Each is read from left to right, or from right to left if it is marked, `search (← e)`. As a lemma it is still applied as it is stated, whichever way it is marked.
They rewrite as `simp` does: wherever an instance stands, all together, until none applies, and under `simp`'s tests for what would never end.
But `search` takes no lemma whose instance the goal reaches by another road: write an argument that tells its type, `search (abs-mul x _)`.
An equation that fits its own result again, like `f x ≡ f (f x)`, is left out of the rewriting once it has looped.
An equation's premises are proved by the same search, with the same list: `i < length l` of a lemma about reading `l` at `i`.
The whole rewriting counts as one lemma toward `depth` and `fits`. What is left, and the equations' premises, are proved one lemma lower.
Each premise that is searched for takes one more from `fits`.
No entry is taken there as a definition to open: for that, `simp`.
Hypotheses are not rewritten: `P 7` is not proved from `h : P (back s).x`. A hypothesis that is a path rewrites only if it is listed.
A goal is rewritten as far as the equations go, which may be past a hypothesis that it would have met half way.
A function type is entered first, so its argument is a hypothesis for the equations' premises.
A goal that is not at rest after 64 rounds is left as it stood, and the search goes on; the refusal, or a note, says so.
That search breaks off once it has taken 1,000,000 steps, and says so. That is looked at between lemmas and between rounds, so one long round may pass it.
It reads under binders for an argument that a lemma shows only there when the call would be refused.
Where no proof is found, a note names each entry that ends in a path and by which nothing can be rewritten, with why. A marked one is named in any case.
The side that would be looked for is a bare variable; or the path lies over a line of types that varies.
Or that side does not show an argument on which something later depends, or shows it only under a binder.
Only entries written in the call itself are named, not the members of a named set.
An equation over a record of laws is listed applied to the record, `search (unit_l MM)`: in `search (unit_l, MM)` the constant `MM` is a lemma.
Where an equation fits a part of the goal and was not applied, a refusal names it and the premise of which no proof was found.
Not at a goal that is a function type, nor of a premise that mentions what the goal itself binds. It shows what the goal was rewritten to.
Put `arith` (`Prim.Native.Nat.Arith`) into the list, or into a set of it, and `search` tries `omega` after its two cheap searches and before the dear ones.
It does so at the call's own goal or a part of it, not at a lemma's premise.
So `search (my_lemmas, arith)` proves what `omega` proves there at its first try, in three million steps.
If that fails, `omega` is asked again, with those of `my_lemmas` that are rules or lemmas at an atom (below).
If all that finds nothing and the call's own goal is a path, congruence closure is tried next: from `p ≡ P y` and `p ≡ P w`, `search` proves `y ≡ w`; from `k ≡ A`, `0 ≡ code_of k`.
It goes by the hypotheses and the entries of the list that are paths as they stand, and by the fields of those that are records.
After all that, if the list holds `arith`, it asks `grind` with that list; a refusal then quotes `grind`'s too.
That has 2,000 steps for each of `fits` (4,000,000 at most), and instances no deeper than `depth` (5 at most).
It does not ask `grind` at a goal such as `ℕ` or a list.
At a record or a pair that holds no data, that comes as a rule before the search for its parts.
It asks sooner, right after the search with the fields, where the goal is plainly a proposition.
Those are orders, equations in ℕ or other data that is plainly a set, indexed (`Vec n`) or not, truncations, `⊥`, and records and functions of such.
It does not ask sooner in a signature or an `abbrev`. Text that computes with that proof, such as a later `refl`, goes by `grind`'s.
A hypothesis that computes very long then costs `grind`'s share of the steps, and a refusal says so.
At a goal whose proofs differ, such as a type variable or a sum, `grind` picks one: `f 0` for `A` from `f : ℕ → A`.
The closure is `cc` cut short: where a term computes long, a listed lemma leaves an argument open, or its last steps are wanted, `cc` may still prove what `search` does not (see `cc` below).
The closure is not tried at a lemma's premise, nor under a binder that `search` enters: bind the hypotheses, `f p y w m r = search`.
A term of the goal, of a hypothesis or of a field that computes very long can then end the call with "`search` broke off". That message gives the ways out, and what the searches had come to.
After the closure `search` looks for a proof of an empty type, from which any goal follows: `⊥` in reach or in a field, or `¬ Q` beside `Q`.
The rewriting, the closure and this look are left out once one of the later searches has broken off.
Neither this look nor the look into fields sees a hypothesis under a binder that `search` enters: for `(A : Type 0) → ⊥ → A` write `f A b = search`.
An empty type is a data type with no constructor and no parameter, index or level parameter; a listed lemma that ends in one is applied too.
A refusal says whether it met a bound, and which lemmas fit the goal.
If none fits and the goal is no path, it names the listed lemmas that end in the goal's relation and lack arguments: give the one that you meant its arguments.
"Not every way was tried" means that a walk over the facts, a rewriting or a tactic that it asked was cut short, that a listed record settled a lemma's argument, or that `parts 0` left a search out.
`search` with no list uses the hypotheses alone.
Among arguments the name takes nothing: `f search x` gives `f` two arguments. With a list or an option write `f (search L) x`, `rw p (search depth 7)`.
An operator after a call ends it: `rw p ∙ q` is `(rw p) ∙ q`. One that begins an argument does not: write `rw p (⌈ k ⌉)`.

```antt
t6 : (P : ℕ → Type 0) (step : (n : ℕ) → P n → P (suc n)) (base : P zero) → P (suc (suc zero))
t6 P step base = search

t7 : (a b : ℕ) → a ≡ b → some a ≡ some b
t7 a b p = search some_path
```

### `grw L t`: rewrite by a relation such as `≤` or `⊢`

`grw L t` rewrites a goal `R a b` by lemmas that end in a relation which need be no path, such as `≤` or an entailment `⊢`.
The list says all that it may use.
A rule, `h : R x y`, is what you rewrite by: the rules are taken in order, each once, and `t` proves what is left.
Leave `t` out where nothing is left: the listed reflexivity closes the goal.
A congruence, `R a b → R (f a) (f b)`, lets the walk go under `f`; without one for `f`, nothing under `f` is looked at.
One with a side condition, `mono : … → 0 < c → R a b → R (f c a) (f c b)`, is passed over unless you list it with the proof `p : 0 < c`: `mono c _ _ p`.
The list also needs `R`'s transitivity, and its reflexivity if a congruence varies several arguments at once.
`h` puts `y` for `x` in the left side of the goal, `← h` puts `x` for `y` in the right side; under a contravariant argument the two change places.
A rule may be named without its arguments where the side that the rule looks for shows all of the arguments.
Write the arguments of a rule where the rule would fit at an earlier place than you mean.
Also write the arguments of a rule where the refusal says that one argument is left open.
A rule's two sides must have one type: one between assertions at different levels takes no step.
The relation may be a field of the lemma's own argument, `o.le x y`.
It may also unfold to a function type: with `Sub P Q = (x : ℕ) → P x → Q x` an `abbrev`, `grw (tr, h) k` proves `Sub P R`.
Keep the congruences, the transitivity and the reflexivity in a `ruleset`, and name that in the list.
(A rule in a set is taken where the set's name stands: the rules' order is the list's.)

```antt
t8 :
    (A : Type 0) (R : A → A → Type 0) (f : A → A) (tr : (a b c : A) → R a b → R b c → R a c)
    (mono : (a b : A) → R a b → R (f a) (f b)) (x y z : A)
    → R x y
    → R (f (f y)) z
    → R (f (f x)) z
t8 A R f tr mono x y z h k = grw (tr, mono, h) k
```

### `cc L`: congruence closure for an equation

`cc L` proves a goal `a ≡ b` outright from equations that you give with their arguments written, and from the hypotheses that are paths.
You need not say in which order or which way round (but see the last line below): it closes them under congruence (`x ≡ y` gives `f x ≡ f y`) and reads the proof off.
Reach for it where you have the facts and would otherwise have to lay out a chain. It enters a `→`: `f = cc` proves `(a b : ℕ) → a ≡ b → b ≡ a`.
`cc` with no list uses the hypotheses alone.
If that leaves the two sides apart, the fields of the hypotheses that are records are taken for equations too: `c.known.given.1`.
Not those inside a field that is a declared record with a type or a family in it, unless its record opens it: list such an equation.
If that does too, it uses the laws of constructors: from `x ≡ P a` and `x ≡ P b` it has `a ≡ b`, and from `x ≡ Q` and `x ≡ P a` it proves any path, and any other type, such as `⊥`.
Last of all it does so with pairs and records: from `(u, a) ≡ (v, b)` it has `u ≡ v`.
Not at a data type with a path constructor, and not for a field whose type depends on an earlier field (the tail of a `Vec`): the refusal says so.
It also has `p ≡ (u, a)` from `p.0 ≡ u` and `p.1 ≡ a`, `suc a ≡ 4` from `a ≡ 3`, `g a ≡ suc a` from `g ≡ (λ x. suc x)`, and what `refl` proves by η.
The closure in `search` leaves these last steps out.
It takes two native literals apart a layer at a time, and gives up at numerals from some 850 up: from `x ≡ 900` and `x ≡ 1100` call `grind`.
It tells short texts and characters apart too, if the codes of the characters are below that.
For others, from `p : x ≡ s` and `q : x ≡ t`, write `cc (ap (λ y. compare y s) p, ap (λ y. compare y s) q)`, with `Prim.Native.String`'s `compare`.
For other characters write `grind (ap code p, ap code q)`, with `Prim.Native.Char`'s `code`.
It does not use a hypothesis `h : a ≢ b`: at `⊥` write `h cc`.
It computes a term's parts before the term. If that takes long, it turns to the fields, to the constructors, and to the goal's and the equations' sides as wholes.
Beside a side of the goal, a hypothesis or a field that computes very long, that can cost millions of steps, or end the call with "`cc` broke off", which names no side.
Then write `cc only (e, r.field)`, which keeps the other hypotheses out; or make the definition that computes long abstract.
`cc` also reads terms from the outside in, computing first what the goal's sides ask for, for some 500,000 steps; the closure in `search` does not.
It does so only if its first, short try left something uncomputed, and no entry has an argument open.
A term and what it computes to count as one, and so does each form on the way, as one definition after another is opened.
But a lemma wants its explicit arguments written (an implicit one or a `_` that is left open is found in the goal or in another equation).
After an equation has been used `cc` computes again where that has put a constructor, a numeral, a record value or an applied λ into a term (`pick n x y` with `n ≡ zero`).
It looks under applications, constructors, pairs and projections, not under a λ, `→` or `×`: for those use `rw` or `simp`.
Hover over `cc` shows the steps that it took.
If it says that the proof that it read off is not well typed, a type depends on something that a step rewrites.
It has then tried other proofs from the same equations and, unless an entry left an argument open, without each equation of that proof in turn, for at most 1,000,000 steps.
Leave out what is not needed (a hypothesis counts too: `cc only L` keeps it out, and so does binding it as `_`), or use `rw`.

```antt
t9 : (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (a b c d : ℕ) → b ≡ a → c ≡ d → f (g a c) ≡ f (g b d)
t9 f g a b c d p q = cc

t10 : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f (zero + a) ≡ f b
t10 f a b p = cc (zero-add a)

t11 : (x : Option ℕ) (a b : ℕ) → x ≡ some a → x ≡ some b → a ≡ b
t11 x a b p q = cc
```

### `omega L`: linear arithmetic over the native numbers

The short form is `primer.md` §6.3.

- **The list.** `omega`, or `omega (h, lemma x)`.
  Its theorems come with the extension `nat`; with that off the file is refused. In an AnTT file the set `arith` in the list adds nothing (elsewhere: `primer.md` §6.3).
  Among arguments the name takes no list: `f omega x` gives `f` two arguments. With a list write `f (omega h) x`.
  Every other entry is a fact, written with its arguments, a rule, or a lemma at an atom (below). One that `omega` cannot read gets a note if the list writes it, and a refusal names it.
- **The hypotheses.** It reads each variable that you could write where the call stands, if its type is a statement that it reads.
  One bound as `_` is not in reach. So bind as `_` a hypothesis that computes very long: it can end a call of `omega`, `grind` or `grind_qf`.
  One whose name is shadowed is not in reach either: if a record `s` costs too much, `let s = s.test in omega` keeps only its field `test`.
  With `only` before the list the call uses just its goal, what the goal binds, and its list: `omega only (h, e)`, or with no list `omega only`.
  An entry may still find an instance among the hypotheses in `⦃ ⦄`, and a call inside an entry sees them all.
  `grind`, `grind_qf`, `search`, `cc`, `hlevel` and `assumption` take the word too; `rw`, `simp`, `grw`, `reify` and `first_of` do not.
  The last bound is read first.
  It first takes the nearest, up to 64 atoms, 128 facts and 24 splits.
  If that proves nothing, it takes all, and all fields of records, for 1,000,000 steps, and as many again in three of its later attempts.
  Definitions are looked through: `a < b` is `suc a ≤ b`, and a name of yours for `a ≤ b` is read if it unfolds there.
- **A record's fields.** Where the hypotheses give no proof, the fields of each that is a record or a pair are hypotheses too, and their fields, as far as `search` goes, then further.
  A field that its record opens, `open p use *`, counts as part of that record.
  The walk over them breaks off after 1,000,000 steps, and the refusal says so: to see what a field says may take much computing.
  One field that computes very long ends the call instead.
  Any other field that is a declared record with a type or a family in it, such as a model with its laws, is not entered: list the fact or the function in it, `omega g.model.small`.
  Not a field that is private to another module, and not what stands behind a definition that does not unfold where the call stands: the refusal names it, if the type is a call of it.
  A record in the list, `omega c.before`, is read by its fields at once.
- **Rules.** A listed lemma whose last argument is no statement that `omega` reads, and whose result is one, is applied to each hypothesis and field that fits it.
  So with `ltb→lt : (m n : ℕ) → T (ltb m n) → m < n` in the list, `h : T (ltb a b)` counts as `a < b`.
  One whose result is not read, and whose last argument is, turns a goal: with `lt→ltb`, the goal `T (ltb a b)` is proved from `a < b`.
  Each other argument must be shown by that last argument, or by that result, and nothing may depend on the last argument.
  A rule is applied to nothing that a rule has made. Where several rules fit one hypothesis, the first is applied, and the others in a last attempt; in a case of a `⊎` the first alone.
  The side that is read may be a pair of statements, and the last argument may be a denial, `¬ (a ≡ b)` at a type of your own.
- **Lemmas at an atom.** A listed lemma that is no rule, and ends in what `omega` reads, is taken at each term that fits it: with `small : (n : ℕ) → f n ≤ 3`, at each `f a`.
  The term is the first in each statement of its result that shows every variable, so write first what the lemma is about.
  The levels of a rule or a lemma are found where its arguments are; else write them, `lemma {1}`, with the arguments.
  A lemma with one premise that `omega` does not read is a rule, and serves only where that premise is at hand.
  Premises come last. Each is looked for among the hypotheses and fields, or proved by `omega`; a refusal names those that were not.
  A hypothesis or a field that is a function counts unlisted, at an atom and never as a rule; and from `h : a < b → P`, the goal `P` is proved from `a < b`.
  So a library's own integers are read as `up z - down z`, by a `ruleset` with a lemma for each operation and a rule for each test (`crates/antt/tests/omega.rs` has one).
  Such an `h` must be bound on the left of the clause. List it too if `P` is a data type with no index, such as `∥ A ∥₁` or `A ⊎ B`.
- **A goal with parts.** A goal is read by what it computes to. A record or a pair is proved field by field, and one with no field, `Unit`, is closed.
  A function is entered: its argument is one more hypothesis, the nearest, whatever its name, and what the function ends in is the goal.
  So `(a ≤ b + 1) × Unit {0}`, `(n : ℕ) → n ≤ a → n ≤ a + 1`, `a ≤ b ↔ a < b + 1` and a declared record of such facts are goals for it.
  The proof is a record, or a λ, of proofs.
  A statement, and a goal that a listed rule turns, are taken as such before anything is entered: `¬ (a ≤ b)` is a statement.
  What a rule has turned is not entered afterward, if the rule's premise fails.
  First it looks at every part and solves nothing. A part that it does not read refuses the call, unless a hypothesis that is a function ends in it.
  Then it solves the statements in order, and the first that fails refuses the call.
  A refusal names the part by its way: what you write after a proof `p` of the goal to come to it. `.1.fits` is `p.1.fits`, `κs` is `p κs`, and `(p κs).0` stands whole.
  Not a field that is data: it finds no value. Not a record with a field that is private to another module. A goal of more than 64 parts has 3,000,000 steps.
  What is in reach is gathered and read once a call, and so is the walk over its fields. Each statement is solved by itself.
- **Parts of the hypotheses.** Hypotheses that share no atom with the goal, directly or through others, do not weigh on the proof.
  It tries what has to do with the goal, and then each other group by itself, which proves the goal if it is absurd.
- **Atoms.** Two terms that convert are one atom.
- **Products.** A product of two numbers neither of which is a numeral is an atom. Where that gives no proof, it is multiplied out, and each monomial is an atom, its factors sorted.
  So `x * y` and `y * x` are one atom, `suc a * b` is `a * b + b`, `(a + b) * c` is `a * c + b * c`, and `n * (2 * p)` is `2 * (n * p)`.
  `2 ^ suc k` is `2 * 2 ^ k`.
  A later attempt takes that step at any base and inside a product, knows `0 < 2 ^ k`, opens `2 ^ (k + 1)` and `a ^ 2`, and reads what only computes to such a power, or to `pred a`.
  It stays linear in those atoms: it knows nothing of `x * y` but that it is at least 0.
  To use a fact times a factor, hand it over multiplied: `omega (mul-le-mul_right l h)`.
  Or call `grind`, which follows the order of a product's factors: from `x ≤ m` it proves `x * y ≤ m * y`.
  A product that multiplies out to more than 64 monomials, before like ones are collected, is an atom of which nothing is known; a refusal says so.
- **Cases.** Each `-`, `pred`, `min`, `max` and each hypothesis `a ≢ b` splits the proof in two, and the splits multiply.
  It splits only a case that it has not proved.
- **Sums, and division by an unknown.** Where all that gives no proof, an `A ⊎ B` in the list, in reach or in a field is taken apart: the nearest 16, then all.
  So is any data type that is declared as `⊎` is, with just two parameters, also as a goal.
  One sum of more than 16 cases is never read, and the refusal does not say why.
  Both sides must say something that it reads: a statement, a record of such, or a `⊎` again.
  And `a / b` and `a % b` bring `b * (a / b) + a % b ≡ a` and `a / b ≤ a`, and `a % b < b` unless `b` is 0.
  A goal that is a `⊎` is proved by the first side that holds: `j < k + 1 → (j < k) ⊎ (j ≡ k)`.
  It decides the sides that are statements, or records of such, in turn; each field of such a record can double the work. Of two sides that are functions choose one: `inl omega`.
  It takes apart no truncation, `∥ A ∥₁` or `A ∨₁ B`, and proves one only by a listed rule.
  `grind` and `grind_qf` open and prove one, as a last resort.
- **What it says when it fails.**
  - "the goal does not follow from what it read": with values of the atoms at which all that it read holds and the goal fails.
    With no atom it shows the goal, computed only where its statement unfolds: where `f 2` is 8, `f 2 < 5` as `9 ≤ 5`, and `f 2 ≡ 5` and `f 2 ≤ 5` as written.
    If it left hypotheses out at a bound, it says so: the values may break those, and the goal may hold.
    Where an atom, `x * y` or a definition's call `g a`, names a variable that is an atom too, it says that the values may be no real counterexample.
    Under `first_of` it says neither that nor what the goal computes to.
    If the goal names a definition that does not unfold there, AnTT tries the declaration again with it on an `unfolding` line, and a note says how that went.
    Not if only a hypothesis, or a field of the goal's declared record, names it.
    If those values are absurd to you, the fact that rules them out is what it lacks. Try `grind` with the same list, or put the fact into the list.
  - "stopped at a bound of its own": it names the bound. List what it needs after `only`, or prove a part as a lemma.
  - "`omega` does not read the goal", or "the part `.1` of the goal": it is none of the forms that it reads.
    What it is comes first, in words, since a long print is cut in the middle: "it is a path with its ends in `T`, and not between native numbers".
    If it is stuck, it says on what: a definition that does not unfold there (an `unfolding` line, which AnTT tries, or a lemma), a variable, or a native operation (a rule).
    For a part that it cannot read, write the record or the λ yourself, with `omega` at the other parts: `(omega, 3)`.

### `grind L`: arithmetic, equations, cases and lemmas in one search

`grind`, or `grind (lemma, h)`, proves a goal outright from the hypotheses in reach and their fields.
Reach for it where a goal wants two of `omega`, `cc` and a case split at once.
It computes each term, joins equal terms, solves for the native numbers, and splits on a sum at hand or on a term on which a function by cases waits.
It does not split a term of a type with a path constructor, nor a term of an indexed family, such as `Fin n`, on which a function matches.
A hypothesis in such a family (`Even n`) it splits last of all, twice at most; or sooner, if all cases close at once.
To build a proof in such a family, list its constructors: `grind (start, next)`.
When all else has failed it opens a truncation at hand, `∥ A ∥₁` or `A ∨₁ B`, where it proves a proposition or `⊥`, and it proves a truncation from what that holds.
An order or equation of numbers needs no lemma for that. Another goal `hlevel` has to prove a proposition, from the hypotheses and the listed lemmas that end in `IsProp`, `IsSet` or `Discrete`.
Two proofs of such a proposition then count as equal, as arguments and as fields. For proofs of an order list `le_prop` (`native.Bridge`):
`f i p ≡ f i q` holds, and `a ≡ b` in `(i : ℕ) × i < n` follows from `a.0 ≡ b.0`.
But `f i p ≡ f j q` does not follow from `e : i ≡ j`: write `λ k. f (e k) (prop→path_p (λ k. e k < 8) le_prop p q k)` (`std.HLevel`).
A call that proves an equation or an order, as `ext a b e` in `yes (ext a b e)`, then counts as a fact.
And a lemma then fits the type of a hypothesis that is a record with a private field.
A lemma is not fitted past proofs: one about `get (set l i a) i p` is not taken at `get (set l i a) j q` by `i ≡ j`. Give it its arguments.
`grind_qf` takes no bare `le_prop`: list it at the type of each proof.
It does not use a path constructor that is listed bare, nor a bare lemma with an argument that only constructors show: give the arguments, `grind (comm a b l)`, or call `simp comm`.
For a path constructor with no arguments call `cc`, `simp` or `grind_qf`.
Like `cc`, it does not conclude `i ≡ j` from `fs i ≡ fs j`, for a constructor whose later field's type names an earlier field: take `ap` of a function by cases.
A test that computes to `compare` says its order with no lemma listed.
It takes the fields of a call's result as facts: `(f n).0 ≤ n + 1` follows from `f : (n : ℕ) → (m : ℕ) × (m ≤ n)`. Of a recursive call it does so if you list it, `grind (f n)`.
List the call too once it has computed, by an equation or a split.
It proves a goal that is a sum, `(a ≤ b) ⊎ (b ≤ a)`, and finds a value that an equation after it tells, `(m : ℕ) × (m ≡ n + 1)`.
Failing that, it tries a term at which what follows is at hand (`k` from `h : P k`), and the constants of a type with at most six constructors (`false`, `0`).
Before the constants come the values in dependent pairs at hand. What the later fields alone name is not at hand: for `(z : ℕ) × (f z ≡ f b)` write `b`.
An argument of the goal's name is: with `Im f y = (x : ℕ) × (f x ≡ y)` an `abbrev`, `grind` finds `a` for `Im f (f a)`.
Last of all it tries `1`, and a number at the bounds that later fields set (no numeral over 16; not a bound inside a sum or an implication).
In a signature, an `abbrev`, an `unfoldable` definition, a `let`'s value or a `where` function that try may wait (below).
It also tries the number that solves an equation, `b - a` for `a + k ≡ b` (not if that number is a numeral over 16), and `suc i` where what follows then fits at `i`.
An exponent is solved for too: `8` for `2 ^ k ≡ 256`.
Where others read the term, or the goal is closed or ends in data, it takes no later value once a limit has cut the try of one short; the refusal names the limit.
That does not hold yet in each case (a known fault): where a value matters, write it.
There it also reads further before it gives up, and a computation that runs on ends the search.
Elsewhere it goes on, and a note shows the term if it then took a later value.
Any other value is yours to write: `(v, grind)`, with a call for each later part of a flat tuple.
It does not take `(a ≤ b) ⊎ Err` apart, with `Err` data. As a goal, write the side, `inl grind`. As a hypothesis, split it by `elim`, unless a term names it.
Inside a goal that has other fields a last try may make up any field that nothing tells, an error or a result, even where the other side holds or such a value is at hand. As a rule a note says so.
It does so as an early entry of a `first_of` too. Write the fields, `(a, refl, inl grind)`, or put first the call that you mean.
`grind_qf` takes such a sum apart, but may make up an error, with no note; and both take a constructor with no field (`none`) at once, with no note, even if you list a value.
Where a later field tells it, as `f n ≡ some x` does, split on `f n` and keep the equation. Or try `grind_qf`.
A hypothesis `(k : ℕ) → k < n → P k` is taken at the terms that fit `P k`, and last of all at its bounds, or at each `k` if `n` is at most 8.
One about `get (a ∷ l) k` is then also taken at `suc i`, for a term `get l i`.
A variable of the right type is no reason to take a hypothesis: if no term in sight fits a call in `h : (x : A) → P x`, list `h a`.
Name a lemma without its arguments. It is used forward, at each term in sight that fits the first call in its conclusion that shows all its variables: write that call first.
Last of all it is also used at the other calls in its conclusion that show all its variables, and `2 ^ k` in it fits `256`.
If that finds no proof, it may go on with lemmas fitted to more terms (the last section of this page).
`steps n` below 4,000,000 also lowers its counts of splits, arithmetic cases, matches, instances and terms in proportion, to a tenth at least.
So where a refusal names instances or matches of lemmas, a smaller `n` can prove what the default does not.
Above 4,000,000 its second course (the top of this page) also has these counts, the depth of splits and the records opened raised in proportion.
There it makes each later search, also those that wait for a count to be met. So `steps 5000000` may prove a goal that was refused at once.
A computation that runs on is broken off 500,000 steps past `steps n` in `grind_qf`, and in `grind` 1,740,000 past the steps of the search in which it stands (in both far fewer on powers).
A level that no argument of type `Type ℓ` tells is taken as 0, by `grind_qf` too: write it, `lemma {1}`.
But `grind` first looks for it in the types of the terms put for the lemma's variables, and then in the term that the lemma fits: a lemma about `size {ℓ} p` is taken at `κ` for `size {κ} tt`.
It also reads the level off a call that has computed to a stuck `elim`, and off a hypothesis that fits a premise.
It does no induction, and knows of a recursive function only what computes and what the lemmas say.
Last of all it unrolls a recursion once, or as far as a written constructor asks: `len l ≡ 0 → l ≡ []` is proved so.
A shut definition does not compute: name it on the `unfolding` line. Where no proof is found, AnTT tries that line itself.
It does not in a probe, a signature or a `mutual` block, nor where `first_of` tells the refusal of `grind` or `grind_qf`.
"The goal does not follow" comes with values at which the hypotheses hold and the goal fails, which the call has checked.
It speaks of the goal as posed: of a recursive call's result only the type is known, so a true statement can get it.
Then give what the call returns as a hypothesis.
"Found no proof" names the terms that it did not look into (list a lemma about them), or the part that is left, or values that it could not check.
It also names the lemmas in the list, and the hypotheses about all values of a variable, that it had not used when it stopped: try such a lemma with its arguments.
"The proof that it wrote is not well typed" says nothing against the goal: take a step first, `rw e grind` or a clause for each case, or bind an equation that is not needed as `_`.
"Stopped at its own limit" names the limit, such as the steps, the case splits (600) or their depth (60, counting each binder that it enters).
List what the call needs after `only`, or prove a part as a lemma.
In a signature, an `abbrev`, an `unfoldable` definition, a `let`'s value or a `where` function a later attempt may wait until the first search is refused.
It waits at a goal that is a sum, holds a value or lies in an indexed family.
It wants the extension `nat`. (The examples of this one are in `crates/antt/tests/grind.rs`.)

### `grind_qf L`: does it follow from the facts alone?

`grind_qf`, or `grind_qf (len-append xs ys)`, is `grind` with nothing to search for: it looks for no instance of a lemma (`qf`: quantifier-free).
The facts are the hypotheses in reach, their fields and the terms that you list.
One bound as `_`, or whose name is shadowed, is not in reach, here or for `grind`: `let s = s.test in grind_qf` keeps only the field `test` of a record `s`.
`grind_qf only (s.test, e)` takes as facts just what you list and what the goal binds.
Under `only`, with any variable around the call, `grind_qf` and `grind` check no values: the refusal says that no proof was found, not that the goal does not follow.
Give a lemma its arguments; its premises may be left.
A bare name serves if all its variables stand in `⦃ ⦄` and the look-up finds them.
It decides equations, constructors, cases and linear arithmetic on the native ℕ together. A stuck call is an unknown.
One call closes a ladder of tests on `Bool`, an enum or `Option` (`primer.md` §6.9).
A hypothesis `(k : ℕ) → P k` is taken only at the variables that the goal itself binds, in their order: for `P 0`, list `h 0`.
It is also taken at the new variable at which two functions are compared, and serves whole where a premise or a part of the goal has its type.
"The goal does not follow" is as for `grind`, with values that the call has checked.
"No proof from the facts alone" shows values and names the terms that it knows no more of: list a fact about them.
"The goal may hold" names what is not first-order, such as a hypothesis with a variable: list its instance.
It also names a value far down in a list that takes too long to compute.
"Builds no proof here" is said of a field that is a value which it did not find, also where `o ≡ some u` tells it and a later part fails: write it, and read the next refusal.
The only limit of a search is its steps: 4,000,000, or what `steps n` sets; all its searches share the 10,000,000 of any call, which a second course has raised in proportion.
Where the goal asks for no value and no one reads the term, it learns from the cases that it closes, and so does `grind`.
It first compares only calls near the goal; if that fails, it compares the others too, on a sixteenth of its steps.
To get the list, probe: `{! grind len-append !}` has a note with the call of `grind_qf` that proves the same goal, if there is one.

### `hlevel L`: `IsProp T`, `IsSet T` and `Discrete T` by the structure of `T`

`hlevel`, or `hlevel (le_prop, ℕ_set)`, proves that a type is a proposition or a set, or that its equality is decidable. It has no depth and no count of steps, and tries every rule at every part.

1. It goes by what `T` computes to where the call stands, also under binders: `(n : ℕ) → IsProp (P n)`.
2. A function type, a tuple and a record whose fields you can write follow from their parts, at any width and depth, dependent or not.
   So do `⊥`, `∥ A ∥₁`, a path `a ≡ b` in a set, and a set from a proposition. None of these needs a list.
3. Any part is also closed by a hypothesis or a listed term of its type, or by a lemma, listed or in reach, whose conclusion, as it computes, shows all its arguments but its premises.
4. A data type `T` with no index and no path constructor is a set if its constructors' fields are, but for those that recur. The term is `T.set_by_fields`, which you can write too.
   It is a proposition by its fields if it has one constructor or none, no recursion, and stands outside `mutual`.
   `Discrete T` is taken too: of tuples, records and such a data type (by `T.discrete_by_fields`), if no later part depends on an earlier one and no recursive field is a function.
   So is `Dec (a ≡ b)` at such a type. For one value and a proposition on it, as in `(n : ℕ) × n ≤ 3`, list `Σ_prop_discrete` and its lemma, `le_prop`.
   Make several values one pair first: `(p : ℕ × ℕ) × p.0 ≤ p.1`.
   For a native type list its own lemma, as `ℕ_discrete`.
   For `IsSet A` from `Discrete A` list `hedberg`.
   Any other data type, a definition that does not unfold there and a type that is stuck on a variable have no parts: they want 3.
5. Otherwise the call is refused, and names the statement that is left. If that waits on a definition, AnTT tries the `unfolding` line.

A type may be a proposition though a part is none, as `(n : ℕ) × n ≡ 0` and `IsProp A` are: list a lemma for it.
A lemma's premise is proved in the same way if it speaks of parts of what the goal speaks of, or of just the same: of `A` at `IsSet (List A)`, of `B a` at `IsSet (W A B)`.
One that binds the ends of a path anew, as `(x y : A) → P → Dec (x ≡ y)` does at `Discrete A`, is proved so once for each type.
It may be a statement of your own: `Coded A → Coded (List A)` serves beside `Coded A → IsSet A`.
To have it of tuples and records at any width, list a lemma for pairs and one that carries it along a retract:
`(to : A → B) (from : B → A) → ((a : A) → from (to a) ≡ a) → Coded B → Coded A`, in any order that the types allow.
`hlevel` applies that lemma at the record's fields as nested pairs, if there is a field and you can write them all.
It does so at such a data type with no recursion, outside `mutual`: list a lemma for a sum if it has two constructors or more, and one for `Unit` if a constructor has no field.
It wants one function each way, that one law, `B` at `A`'s level, and a conclusion that is no function type.
Such a statement may be the goal too, if an entry of the list ends in it. Any other goal but a path or `Dec (a ≡ b)` is refused.
Any other premise might lead on for ever, so it must be at hand: a hypothesis, a listed term, or a lemma that leaves nothing to prove. A refusal says so where that stopped it.
So `IsProp (Q n) → IsProp (Q (suc n))` is no induction here: prove `(n : ℕ) → IsProp (Q n)`, and list that.
An argument that the goal does not show is such a premise: `h : (x : A) → IsProp R` wants a term of `A` at hand.
A lemma on `suc n` fits a native numeral, but `7` is no part of `8`.
A call that has computed shows no argument: `(c : Code) → IsSet (El c)` serves `El c`, and not `El nat`, which is `ℕ`. List `el_set nat` where that type is shut (`IsSet ℕ` needs no list).
An `unfolding` line makes calls compute too. Then call `hlevel` in a definition without the line, and unfold that definition where you compute with it.
An argument that the goal does not show must be at hand; a dimension, or a level that only a call showed, is not found: list the lemma applied.
A binder of a dimension is not entered: bind it in the clause.
There is no rule for `PathP`: for a square in a set write `prop→path_p _ hlevel _ _` (`std.HLevel`).
A record's field is no evidence until it is listed: `hlevel r.is_set`.
An earlier part of a tuple or a record is a hypothesis of the later ones.
Only the step limit, which it has to itself, or nesting too deep stops it. A record or tuple is taken in halves first, so hundreds of parts are cheap.
If it needs an earlier part as a hypothesis, fails, or is asked for a code, the cost grows at least as the square of the parts, and about a thousand may meet the default limit.

```antt
t12 : (P : ℕ → Type 0)
    → ((n : ℕ) → IsProp (P n))
    → (k : ℕ) → IsProp (P k × ((n : ℕ) → P n → P (suc n)) × ¬ P zero)
t12 P h k = hlevel
```

### `assumption L`: each part of the goal from what is at hand

At hand are the listed terms, the hypotheses, and the fields of those that are records, at any depth. It applies no lemma.
Up to `Type 0` only the step limit, or nesting too deep, stops it.
A listed name counts at its whole type. If it has level parameters, write them where it takes arguments or its fields are meant; unwritten, it comes after the hypotheses.
A path whose ends convert is `refl`, also under `→` and `×` if all parts are so, before any term at hand.
Any other goal is a term at hand of its type; else a function type over a term is entered, and a record is made of its fields.
Not a record in which a field's type depends on an earlier field.
It tries the goal with no fields at hand, then with the near ones, then with all, so it can build a record though a field at hand has that type.
If several terms fit, it takes a listed one first, then the hypothesis bound last, and what the goal binds after those, the first bound first.
It guesses no witness: `(n : ℕ) × P n` wants a term of that whole type.
A field whose type is a record declared above `Type 0` is entered if it is listed or its record opens it, `open p use *`.
Else it is entered last of all, if it holds no type and no family of types, within 128 records (pairs included) and 1,000,000 steps.
A refusal names up to twelve parts that are left, but none after one that a later field's type names; under `first_of`, the first alone.

```antt
t13 : (P : ℕ → Type 0) (n : ℕ)
    → P n × (P zero × n ≡ zero)
    → (P (suc n) → n ≡ zero × P (suc n)) × n ≡ n
t13 P n c = assumption
```

### `first_of (c₁, …, cₙ)`: the next call, if one is refused

`first_of (search L, grind L')` makes the first call, with all that it tries, and the next if that is refused.
Each entry is a call with a list or nothing and no other argument, with its options, or another `first_of`.
A call that would wait alone for a later argument to decide the type of a hypothesis waits here too.
The next call is made after one that "broke off" too (as a rule not inside the list of a call that is not made, or beside another entry that failed).
It goes on after a call that does not read the goal (`omega` off arithmetic).
It goes on after one that cannot use its list (a loop that `simp` names, a `_` that `cc` does not find); a note names the first such.
It goes on after a `simp` that rewrites nothing, also if its list names what does not unfold there.
So too after one in whose list a call is refused, as in `rw (l omega)`; the rest of that entry is still checked.
What needs that call's term is not, and a note says so.
Else an ill-typed term in any list is an error; one with a hole ends the row at its call.
So does a refused call whose list has decided a blank outside it, or that has met one that is still open: write the blank that it names.
To a call inside a list a `_` of that list is open too, as in `simp (l _ omega)`: write it.
In a lemma that states a plain proposition, such as a path between numbers or `a ≤ b`, the row goes on there, if nothing else in that list is left undecided.
A refused call with an `unfold … in` in its list ends the row if a blank or a hole is open around it.
Nothing follows the "does not follow" of `grind`, `grind_qf` or `search arith`, unless a later call lists more than bare names of lemmas, definitions, axioms, sets and constructors.
After `omega`'s values the next call is made.
It does not go on because a recursive call cannot be made at what `rw` or `cc` finds for its `_`: write that argument.
The terms in the lists of calls that are not made are still checked, but for a call inside them that waits for its goal or is refused.
If all are refused, you read the first refusal by a call inside a list; else the first that says what to mend in a call; else `omega`'s on a goal that is stuck, or one that nested too deep.
Else it is the first, passing over an `omega` or `hlevel` that does not read the goal. Where values end the row, you read those.
As a rule a line that begins "also tried" names each other call that stopped at a limit of its own.
The calls share what they compute: a later call may pass only after an earlier one, or fail after it.
If a call passes alone, put it first: it passes there too, unless a blank is open around it, or the list of a later call is refused, which is read without making that call.
The first call that passes gives the term, so at data put first the call that you mean: `grind` may make up a value, or take `none`.
Each refused entry makes its last tries before the next, which may cost `grind` a million steps and more.
So put cheap calls first, `first_of (cc, grind)`, or give a call that is meant to fail fast a small `steps n`, which drops its last tries.

### `reify c`: the expressions for a proof by reflection

A solver written in AnTT proves `run env a ≡ run env b` from a test on the expressions `a` and `b`. `reify` finds them, and `env`.
Its goal is a record of expressions, perhaps a list of values, and one path `run … e ≡ t` for each expression; `c` is the constructor for atoms.
State the solver's lemma over that record, `by_ring : {s t : A} (q : …) → test q ≡ true → s ≡ t`, and call `by_ring (reify var) refl`.
The call waits for `s` and `t`: between two such calls in a chain of `∙`, write the middle term.
`run` matches on one constructor at a time: no record or tuple pattern left of the expression, and no catch-all clause in a `mutual` block.
A clause with a nested pattern is not used, and if such a clause recurs the call is refused.
`run` and its look-up of atoms must unfold at the call, and its operations must not. The clause for atoms is the look-up alone, and gives atom `n` element `n` of `env`.
`std`'s `&&`, `||`, `not`, `cond` and `++` are `abbrev`s, so a clause that applies one directly to a field's value is not used.
Define shut copies, `simp` the goal into them, and unfold them for the test, `simp shut (by_taut (reify var) (unfold ◌∧b◌ in refl))`.
A clause is used if it applies such an operation to its fields, each in one way. A clause that is just its one field reads constants.
A constant is made of constructors, records and numerals. For one that holds a shut proof, let a clause build it: `run env (ratio n d) = rat (frac n d)`.
A clause may hand a field to another evaluator, and may be `→` or `×`: so statements are read over terms, `says env s ≡ G`. List a constructor for each type that has atoms.
A clause that is such a call alone, `sval env (term p) = pval env p`, is not used.
`A × B × C` is one record of three, and not `A × (B × C)`, so a clause `p × q` does not read it. Regroup the goal first:
with `nest : (A × B) ↔ record { left : A; right : B }`, `simp nest (simp (← nest) t)` checks `t` against pairs in pairs.
What no clause reads is an atom, one up to conversion. If `env` is no field of the record, each atom must be in it, and the look-up must match on the number.
A term is read as it computes: native `2 + 3` is `5`, and no sum.
Atoms are numbered as they are met, so the test should not go by their numbers. If it fails, a note names the atoms, and the clauses that were not used (not in a probe).
Where an operation computes to a record or a λ, as on pairs and functions, its call is one atom, and the refusal says so: rewrite it to a shut copy by a `simp` set first.

```antt
data Expr : Type 0 where
  var : ℕ → Expr
  op : Expr → Expr → Expr

abbrev nth : List ℕ → ℕ → ℕ
nth [] i = zero
nth (x ∷ xs) zero = x
nth (x ∷ xs) (suc i) = nth xs i

abbrev run : (ℕ → ℕ → ℕ) → List ℕ → Expr → ℕ
run f xs (var i) = nth xs i
run f xs (op a b) = f (run f xs a) (run f xs b)

-- it finds `y ∷ x ∷ []` and `op (var 0) (op (var 1) (var 0))`
t14 : (f : ℕ → ℕ → ℕ) (x y : ℕ) → (xs : List ℕ) × (e : Expr) × run f xs e ≡ f y (f x y)
t14 f x y = reify var
```

### What a call tries before it refuses

A call first goes by the terms as they stand and compute at their heads.
If that finds no proof, it goes on with means that could have lost a proof had they come first: wherever it stands, and before the next entry of a `first_of`.
You write nothing for that. It gives a proof, or as a rule the first refusal stands. It all counts as the call's work, also for `search`'s `steps n`.
After values that `grind` has checked and at which the goal fails, only the later attempts of `search` follow.

At once, and for 1,000,000 steps an attempt, each tactic matches a record in a lemma by its fields, `g (x, y)` against `g p`.
An equation that then fits its own result for ever, `g (x, y) ≡ 1 + g (next x y)`, can cost `simp` those steps.
After its first rewrite `simp` applies it only where the pair is written; elsewhere write its arguments, `simp (l p.0 p.1)`.
`search` rewrites without such a match first; if a rewriting is refused with calls opened, a later attempt keeps them as they are written.
`rw`, `simp`, `grw`, `omega`, `cc` and the search for a side condition find a lemma's arguments under a λ, a function type or a record type, and at a call that a fired clause left.
But `omega` finds no function that the lemma shows only applied under a binder, as `b` in `λ x. suc (b x)`: write it.
A lemma on a `where` function `w` fits where a `_` was filled by `w n`, and `rw` fits a listed `h : P (w n)` to a premise `P (w k)`.

`rw`, `rw … at h` and `grw` read the goal one way, and their last argument once. If that is refused, a note shows what was left to prove.
Where `rw` rewrites too much (inside a record, in cases, in what a call computes to), or a case computes long, write `simp` or the motive.
Where `simp L t` does too little, write `simp L (simp L t)` or `rw`.
In a step of an induction `simp` may also rewrite a function's own clause inside a stuck call, on one side alone, and be refused: call `rw` with the same list.
If one equation makes a clause fire, the next may pass over the call that is left, in `rw (qs, fs) at h` and in two calls (a known fault).
State the type in between: `let h2 : T = rw qs at h in rw fs at h2`.
At a call whose clause has fired, give a lemma the recursive call's arguments: `simp (go-eq l) t`, `grw (tr, go-eq l) t`.
`simp` goes on if it has rewritten nothing, or has no last argument and has not closed the goal: into the cases of a stuck `elim`, then with each call opened whose clause has fired.
If the cases took too long, that last is a last try, made only if there is no last argument and the goal holds no data.
So are the calls as written, if either took too long and a line was refused, or if the rounds ran out of steps after that.
Then `simp`, `omega` and `search` take a lemma or hypothesis that fitted a call at a constructor at the recursive call that the clause leaves.
Then `simp` rewrites calls that are applied further.
One more try makes the rounds again on the goal with what has computed written out, for 1,000,000 steps.

In up to three later attempts `search` finds a lemma's arguments as the others do; as a rule there is none once `grind`, which matches so by itself, has refused.
A fourth, a last try, looks up the premises in `⦃ ⦄` that stand in a lemma's way; one search more fits functions that a lemma applies under a binder.
`omega` takes an implication at each atom that its result names, if that shows all its variables, and reads a power and a predecessor by what they compute to.
It and `grind` take the step of `a ^ suc k` at any base and inside a product; later they also know `0 < 2 ^ k`, and open `2 ^ (k + 1)` and `a ^ 2`.
A `grind_qf` that has met such a power does all of this in one try, on a small part of its steps.

A lemma whose key holds a long λ or the cases of an `elim`, into which a clause, a tuple or a `let` has put a value, is found in one last try alone, for a proof.
In a `let`, a `where` function, an `abbrev`, a signature or a type, that course is made at a plain proposition alone.
A hole in the type of a hypothesis bars that course, so a sketch may be refused where the finished text passes.
Elsewhere, and where the key applies a written λ or projects a written record, it may be missed.
Give the lemma its arguments, or give that code a name by a definition; if the arguments are written, list it bare; under `let`s, state the step as a lemma over variables.

A lemma that ends in `x ≡ y` of two variables is tried wherever two terms are wanted equal, which takes many steps.
To avoid that, end it in a pair, `(x ≡ y) × Unit {0}`: `grind` then starts from its premise, which must show both variables in calls.

`grind` goes on in the case that it left open, with each of these that its search has asked for. If a limit ended the search, it searches anew with them.
- It makes that later attempt where others read the term, reads a listed law at an instance that has unfolded, and puts an equal sum or product for a factor.
- Its keys, the calls by which it finds a lemma, fit more terms, for some 15,000 steps, and on if that closes what was open:
  `eqb` fits `λ a b. eqb a b`, `xs ++ ys` fits `(x ∷ l) ++ m`, a key may lie over ten constructors deep, or in the fields of `(n : ℕ) × (n ≡ g x)`.
  If that fails, one more try has further means (`grind_qf` makes it too): a record in a key opens the term that it meets, and `a ^ (m + suc n)` takes its step beside `a ^ (m + n)`.
- Last, it opens truncations and joins proofs; so does `grind_qf`, but not `search`'s `grind`.
  That is no last try: it is made under a small `steps n` too, also at a goal that asks for a value.
  If it comes to values at which the goal fails, you read those. If the try is too short for your goal, write `∥∥₁_rec (hlevel L) grind h` or `∣ grind ∣₁`.

Then it searches anew, for each of these that the refusal asks for:
- After a limit it reads a chain of records that open a field whole, then only its near part; and it lets records wait that are merely lifted above `Type 0`.
  If it stopped at the distance at which lemmas are taken, and cases rather than instances made that long, cases inside cases no longer count.
- For a proof, it has those means from the start if a factor was put in late, a record was sought by its name in vain, or a listed lemma had no instance.
  It also reads code that stood too deep inside other code.
- One course takes any two proofs of a negation for one term, for a proof. It and those below are last tries.
- If it has read a function `λ x. f x` as `f`, a refused call has one more course that leaves it as written, for a proof.
- A further course, on the same terms, holds the cases of two matches, or two long λs, for equal if they differ only in parts that name none of their binders, and those parts are equal.
  (Short λs, function types and record types are read so from the start.) After that course a probe offers no call.
- If a try or an instance of a lemma has nested too deep, a course gives up such work and goes on. At a plain proposition the first search does so itself.
- One reads values to 256 constructors, for a proof.
- If it found no value for a field of the goal, it is made once more as `grind_qf`.
  That call has a quarter of the steps and no lemma with variables. A note tells that it gave the term.
  It gives no value in an `abbrev`, an `unfoldable` definition or a type.
