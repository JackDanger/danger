# AnTT's primer, the fine print of §6: pitfalls, with the measurements

The short form is `primer.md`, beside this page, under the same section numbers.
Read that first.
What `simp` does at native numerals is in `primer-tactics.md`.
`rg -n '^#' docs/primer-pitfalls.md` lists what is here.
AnTT's tests (`crates/antt/tests/primer.rs`) check the errors named.

## 6. Pitfalls

### 6.1 A λ or a tuple needs its type: `ExpectedFunctionType`, `ExpectedRecord`

- **A λ or a tuple needs its type from somewhere in the application around it.**
  As an argument it usually has it.
  The expected type of the whole application is consulted before it: `Π_prop (λ a. …)` against a known goal is fine.
  And a check that still lacks its type waits until the rest of the clause's right side has been read: `(a, b) ∈ s` and `ap (λ r. r.0) e` are fine too.
  Where nothing in the application decides the type you get `ExpectedFunctionType` or `ExpectedRecord`, at the term that lacks it.
  Give the head's implicit by name, as the message says, or move the literal into a `where` helper or a typed `let`.
  A λ whose binder is a tuple pattern may get `unsolved` instead. At the head of an application, or under an untyped `let`, the error is `CannotInfer`.
  Annotating a λ's binder, `λ (x : T). …`, helps where the message offers it (a tuple pattern or a projection of `x` that needs `T`), not where the λ itself has no function type to meet.
  It helps too where the λ heads an application or stands under an untyped `let`.
- **A constructor that is short of arguments is a plain function**: its parameters, its left-out arguments and a `_` among the written ones cannot name the missing ones.
  With `w : ℕ → W n`, `w` is no `(x : ℕ) → W x`: write `λ x. w x`.
  So too where only the result tells an omitted argument on which a field's type hangs: for `v : {b : Ty} (x : El b) → Val b x` at `(x : ℕ) → Val t x` write `λ x. v x`.
- **A section says only that it is a function**, if it leaves a parameter or an implicit out and its type is still open: write the type.
- **Write the family** of a function that goes to a dependent combinator, if it stays unsolved: `cong (inj {A = A} i) p`, with `inj i : A i → Sig A`.
- **Proofs of `⊥` and of `¬ A` are all equal, so they tell nothing.** An argument that shows only inside such a proof stays unsolved (`n` in `T (h n)`, with `h : ℕ → ⊥`): write it.
  So does a proof that an `abbrev` hands to `omega` or `grind`, which may use it only to refute a case: write `h` in `l n f h e`.
  Write it in a tactic's list too: left out there, it is read off as written, or the tactic chooses it.
  Two hypotheses or instances whose types differ in such proofs alone have one type: name the one that you mean, in a tactic's call too, which goes on if a look-up fails.
  But for `hlevel` and `assumption`, a tactic's call still goes by how such a proof is written, and may refuse a goal that is typed only by this rule.
  State the equation at the proof that the goal shows (`let e' : f k ≡ n = e`), for `rw e'`, `simp e'` or a bare `cc`; `cc e'` refuses it.
  In a recursive call write such an argument out if it changes: left out, it counts as unchanged, and the function may then compute otherwise than a twin that writes it.

### 6.2 "stopped at the step limit": `ResourceLimit`, `--step-limit N`, slow checks

- **"Stopped at the step limit".**
  Every declaration's elaboration and kernel check run under a deterministic limit, fifty million steps by default.
  The refusal says which text was being elaborated, where the steps went, and often the two types being compared.
  Where it was the kernel's check that met the limit, the first words say so, and any figures come from a second elaboration.
  Look at the two types that it shows, and at where it says they differ: two large numbers are compared by counting.
  It may also quote two calls that AnTT "had gone on to compute": many steps went there, so read them first.
  If the two should not be equal, the mistake is often right there.
  If they should be, prove that by a lemma and rewrite with it: AnTT was about to compute both.
  If they hold a `?N`, write that blank first.
  Where the steps went into compiling and confirming clauses, there are three usual causes.
  The match is genuinely large, and `--step-limit N` is the remedy (the first run under another limit checks again all that is imported).
  Or an index of a type it matches on holds a computation.
  So may a hypothesis on that index with a large unary number, `h : r ≡ n + 1000 * 1000` before `Vec n`: state it after the matched argument.
  Or a right-hand side is costly to confirm: AnTT reads it twice, and the kernel checks it in the compiled function and again in the clause's equation.
  Then move that right-hand side, or its costly part, into a top-level definition that matches on nothing.
  That top-level definition has only variables on its left.
  Hand that top-level definition the clause's variables (`docs/slow-checks/2-clauses.md`).
  Where AnTT compares two terms that begin with different definitions, AnTT unfolds first the definition whose module stands higher in the import graph.
  If the two definitions are in one module, AnTT unfolds the later definition first.
  The definition that AnTT unfolds first may be the costly one (`docs/slow-checks/5-order.md`).
  As a rule that does not depend on how you run AnTT: a file checked alone and `antt check DIR` take the same steps.
  What else it can be, how to see which, and what to do about a check that is merely slow: `docs/slow-checks.md`.

### 6.3 and 6.4 Arithmetic: `omega`; no `linarith`, `ring`, `decide`; the laws of ℕ; native numbers

- **Linear arithmetic over the native numbers is `omega`** (`primer.md` §6.3).
  AnTT has no tactic `linarith`, `ring` or `decide`.
  For an order or an equation with variables that `omega` does not prove, try `grind`; then lemmas, either by hand or with tactics (§4.9, §4.10).
  The tactics for proving an order or an equation with variables from lemmas are `rw`, `simp`, `search`, `grw`, `cc` and `grind`.
  The tactic `grw` is for `≤`.
  The tactic `cc` is for equations.
  `dec_le`, `dec_lt` and `ℕ_discrete` (`native.Decide`) decide as functions into `Dec`.
  The laws of ℕ are in `std.Nat`, and for the native numbers in `native.Nat` (`lib/native/src/Nat.antt`), most of them under the same names.
  `native.Laws` holds those names once more, as the fields of a record, and is not what you import.
  On the native numbers closed arithmetic computes natively: `2 ^ 8 * 2 ^ 8 ≡ 2 ^ 16` and `1 + 1 ≡ 2` hold by `refl`.
  An order between numerals is `le_by_compare 9 64 tt : 9 ≤ 64`.
  The term `le_by_compare` comes from `native.Bridge`.
  A strict order between numerals is `le_by_compare 10 64 tt : 9 < 64`.
  These orders need `from native.Bridge use le_by_compare, IsLe` and the line `unfolding IsLe`.
  `n < m` is an `abbrev` for `suc n ≤ m`, so a proof of one is a proof of the other.

### 6.5 A goal does not compute: which argument a function splits on

- **See that a function unfolds where you stand, and which argument it splits on,** before expecting a goal to compute.
  It unfolds if the `unfolding` line under your signature names it, or names a definition whose own line does, or if it is an `abbrev` with no `unfolding` line of its own (§4.11).
  It also unfolds inside an `unfold … in` that names it.
  `std.Nat`'s `◌+◌` recurses on its second argument: where it unfolds, `n + zero` computes and `zero + n` does not (`zero-add`).
  A function stuck on a variable stays a call, and the goal says what it waits for, "`0 + a` computes no further: `◌+◌` matches on `a`": split on `a`.
- **After a clause has fired, a lemma on `f (suc a) b` may miss `f 2 n`**, or take a later place (a known fault).
  Give it its arguments, `rw (lf 1 n)`; or write the implicit, `{m = f 2 n}`; or state the step by a typed `let`.
- **`rw e` may break off beside a recursion at a numeral** that the `unfolding` line opens: call `simp e h` or `cc`, or rewrite in a lemma without that line (a known fault).
- **Clauses that each match another argument or field multiply.** k of them over types with n constructors make up to nᵏ cases: write a ladder of tests instead.

### 6.6 Recursion on a value of an indexed type: match the value, leave its indices as variables

- **In a recursion on a value of an indexed type, match the value, and leave its indices as variables.**
  AnTT splits the leftmost argument at which every clause has a constructor pattern, and an index stands to the left of the value that it indexes.
  Take `F2 R : List A → List B → Type 0` with `fcons : {a : A} {b : B} {l₁ : List A} {l₂ : List B} → R a b → F2 R l₁ l₂ → F2 R (a ∷ l₁) (b ∷ l₂)`.
  Write `flip (fcons h t) = fcons h (flip t)`.
  If the right-hand side needs a head or a tail, name the constructor's own implicit arguments: `flip (fcons {a = x} {l₁ = xs} h t) = …`.
  With the indices written as patterns AnTT splits the lists first.
  That is so for implicit ones, `flip {l₁ = x ∷ xs} {l₂ = y ∷ ys} (fcons h t) = …`, and for explicit ones, `flip (x ∷ xs) (y ∷ ys) (fcons h t) = …`.
  Then the cases in which one list is empty and the other is not have no clause, and only the third argument's type shows that they cannot be.
  They are missing (`MissingCases`) until each is written as an absurd clause (§4.5): `flip [] (y ∷ ys) e = elim e [ ]`, `flip (x ∷ xs) [] e = elim e [ ]`.
  One catch-all below the others, with that body, covers them too.
  So written, the function takes three to five times the steps (`docs/slow-checks/2-clauses.md` has a toy to run).
- **Don't compute on a value of an indexed type that `subst`, `rw` or `coe` has moved.**
  A recursion through it can meet the step limit at the smallest sizes, and so can a tactic that has it in reach (a known fault).
  Every type over the library's `Mu` is indexed: `rw e` on a pair `(t : Tree) × P t` moves the tree too.
  Take the pair apart first and rewrite the proof alone, or keep what is moved behind an abstract lemma.

### 6.7 and 6.8 What is computed when: arguments, fields and `let`s wait

- **An argument, a constructor's field and what a `let` binds are computed when something first reads them, and then once.**
  So `cond`, or any if-then-else that is a function, stops a recursion: with `g (suc d) j = cond true 7 (suc (g d (suc j)))` the fact `g 4000000 0 ≡ 7` takes under 30 kernel steps.
  So does the first cell of a table of 200,000.
  `antt nf` computes so too.
- **A recursion that calls itself at its own result,** `f (suc n) a = f n (f n a)`, costs the elaborator steps linear in `n` only while that result computes.
  AnTT finds a call again by its arguments' values, and a call of a definition that is still folded is no value.
  With `f zero a = flip a`, `f` and `flip` both `abbrev`s, the kernel takes some 3,600 steps at n = 16 and at n = 24.
  Under a `let` or beside a hole the elaborator adds at most some 260,000. Under `simp` it doubles with each level, memory too: 1 GB at n = 21 (a known fault).
  If that definition only hands its argument on, as `g a = a` in `f zero a = g a`, the kernel doubles too: 600,000 steps at n = 20.
  Write the base case by clauses, `f zero true = false` and `f zero false = true`, or match on the inner result: `f (suc n) a = elim (f n a) [ true ↦ f n true | false ↦ f n false ]`.
- To see how a cost grows, state the fact at sizes n, n + 4 and n + 8, and hold the steps against the work that the function has to do on paper (`docs/slow-checks/7-function.md`).

### To rewrite one occurrence only

- **To rewrite one occurrence only**, use `ap (λ x. …) p` with the context written out; `rw` takes every occurrence of the first instance that it finds.

### A slip by which a statement says something else

- **A tactic in a statement.**
  At a goal that is data `search`, `grind`, `grind_qf` and `assumption` choose a value: `(i : ℕ) → i ≤ search i` is admitted as `i ≤ i`.
  A function named `search` that you forgot to import is the tactic.
  Read the note that says that a term was chosen; it misses some types, such as indexed families (a known fault).
