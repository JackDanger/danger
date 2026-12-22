*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

### 6.8 What the kernel is asked beside a definition

Four things: that every written clause holds by computation; that text which is read and dropped is well typed (s4 §4.16), and a twin equal to what it stands for (s4 R4.12.11); whether two sides of a long comparison are equal (s4 R4.1.12); and, while a tactic runs, whether its proof has the goal's type.
Code: `antt-refiner`'s `matches/clauses.rs`, `stated.rs`, `called.rs`, `again.rs`; `lift.rs`.

**Every written clause holds by `refl`** (matches §13).
A clause `f p̄ = e` states an equation, and the function is admitted only if it holds of what was compiled.
The check is a net under the compiler of matches: the kernel types the compiled term, and does not know the clauses.

- R6.8.1 **By whose word.**
  Once `f` is admitted the kernel is asked, from nothing, whether `λ Γ Δ. refl` has the type `(Γ Δ) → let f′ = f Γ in Id T (f′ p̄) e`.
  If `T` is no Kan type, it is whether `f′ p̄` lies in `T [ ⊤ ↦ e ]`.
  A clause that is asked by itself (R6.8.2) is the judgment `λ Γ Δ. f p̄ ≡ λ Γ Δ. e`.
  For a sealed `f` stands `f.@unfolding *`, under the proofs of its line's symbols.
  Nothing is asked beside a hole or an open blank.
- R6.8.2 All clauses of a function are one question, over the variables that they have in common; if the answer is no yes, they are asked one by one, which places a no (`ClauseNotConfirmed` at the clause) and makes a limit a clause's.
  The definitions through which the compiler computes (`rec_below`, `Below`, `no_confusion`) are handed along, to be unfolded first; that moves cost alone.
- R6.8.3 **The left side** comes from the text and the declared type, by a walk that shares no reader with the compiler: a variable for each name, blank and omitted implicit; index equations in order, by first-order steps (equal; a variable; a record by its fields; one constructor; a field of a variable by η); what is stuck waits.
  Δ is the variables that are left, in the order of dependence.
  Where the indices stay stuck, the clause is stated over its leaf's own variables, and the text is held to what stands there.
- R6.8.4 **The right side** is the clause's text, read a second time in Γ and Δ, with the functions as variables of their declared types, in a trial that is dropped.
  It takes `where` functions, tactics' terms, inner forms and the constants of `unfold … in` from the first reading, carried over from the leaf, so what is nested is not read again for each level; the text under `unfold … in` is read again and held to its constant.
  The leaf's variables are matched to the statement's by place; each argument, and what each name stood for where the body was read, must convert with the statement's.
- R6.8.5 A catch-all states one equation for each case that it covers (the list is the compiler's), and no earlier clause may fit the case.
  A clause whose body is `elim y [ ]` states none.
- R6.8.6 A `where` function's clauses are held to its lifted definition as soon as that is admitted.
- R6.8.7 **An `elim` expression** defines a function of its context, and each case is a clause of it; `(x → h)` is that function at `x`.
  A bare `elim [ … ]` that is a definition's body is held to the admitted definition.
  Not asked, with a note: one that is bare or not flat, and heads a nest of more than eight such, itself counted (the inner eight are).
  A *flat* one (names and `_` under each constructor, and a motive or no index) is the kernel's own rule, and is held here: each case stands as the method of its constructor, or the elaborator's conversion says that its equation holds.
- R6.8.8 **The equations are kept.**
  Those of a function's clauses whose right side names a function of the block, at a Kan type that is no cube and under no dimension, with no `unfold … in`, no bare `elim` for a body and (in a block) no `where` function, are admitted as ONE definition `h.@clauses`, a record of their proofs over the binders that they share, `h` being the head of the left side.
  A yes stands for their questions; `rw` reads it.
- R6.8.9 **Where the text cannot be read so** (it is refused or left open there), the right side is the term that the leaf read, each recursive call as it is written and each hypothesis as its call.
  The text is then read once more at the leaf, and must meet that term, unless it cannot be read by itself there either: then nothing holds the term to the text, and no report says so; so are the subject and motives of an `elim` outside all clauses.
- R6.8.10 A clause that is read otherwise the second time, cannot be stated, has no leaf, has it at other arguments, or was noted and not asked is `Internal`.

*What the check does not show.*
It does not make the terms the text: both readings go by the same rules of §4, so a fault in those stands on both sides.
Coverage and descent are the compiler's word: `f (suc n) = f (suc (suc n))` holds by `refl` of more than one total function.
Where the calls descend and the clauses cover, no wrong resolution passes.

**The order of a group's parts**: the signature's dropped text and `elim` expressions, before the body is read; items as they are made; dropped text; the symbol; each member's holder and constant; the clauses; the `elim` expressions.
The first part that is not answered yes refuses the group, and all is withdrawn; but for a tactic's question, that of a comparison (whose rule refuses in its own words), a question of several clauses (R6.8.2), `h.@clauses`, and what is derived (R6.7.1).
In the run for words (s4 R4.1.13) a refusal of the kernel's is placed at the node that it names, or at the first clause whose body it refuses alike.
Each part is a task under the same limits; its steps are reported with the kernel's, and its reads go to the group's for the cache.
