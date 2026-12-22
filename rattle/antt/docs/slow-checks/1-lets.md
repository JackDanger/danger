# 1. Chains of `let`s

*[The index](../slow-checks.md) has the looks and the words.*

But for the shape below there is mostly nothing to cure: what AnTT fills in shares its repeated parts.
Only `let`s that each bind an `elim` cost the square of their number (K 775 at 20, 33,305 at 160).
Sixteen `let`s that bind functions, each using the one before twice, take E 665, K 79 with the implicit arguments left out, and E 645, K 72 with them written (`E1Fun`; `E1Slow`, `E1Written` and `E1Clause` bind plain values).
But where a comparison or an `unfold … in` has to compute such a chain on variables, it doubles, and 24 links meet the step limit: make the functions definitions, which stay shut.
Blanks, indices and types that are carried across thousands of `let`s cost the square of their number: write the arguments, or cut the proof into lemmas.
So does a chain of `∙` over a lemma with levels left out, if one has a bound: write the levels.
A chain of some hundred `let`s with a tactic's call in each can cost the cube of its length, since each call is handed what stands before it (a known fault): name the hypothesis that the call needs, under `only` where the tactic takes it, or cut the proof into lemmas.
If a chain does double, report it.
In a dear declaration a note `large solution` names what took long to write out: write those arguments.
`antt print` binds the repeated calls of a very long term by `let`s of its own.

**One shape blows up: a function that grows from step to step (a known fault).**
A rule's result type holds a λ or a record literal over its implicit arguments, and a chain of steps leaves them out:

```
seq : {φ Φ : Tf} → Stmt φ → Stmt Φ → Stmt (λ Ψ. φ (Φ Ψ))   -- slow: antt writes each step's function out whole

abbrev cmp : Tf → Tf → Tf   -- (a) name the composite in the rule's type, once for the library
cmp φ Φ = λ Ψ. φ (Φ Ψ)
seq : {φ Φ : Tf} → Stmt φ → Stmt Φ → Stmt (cmp φ Φ)
```

The cost is the square of the number of steps, but it doubles with each step whose rule names a found function or a continuation twice, as `λ x. f (f x)` or a branch does: 25 such statements of a `do` block pass 3 GB.
By (a) it is linear (0.1 s at 1,600 steps), or the square if a `let` binds each step; in a monad, name the composite of its bind, `abbrev bindw v u = λ k s. v (λ a t. u a k t) s`: 500 binds then take under a second.
At a limit a note names the rules of this shape that are called most and, for a short rule of the same file, the `abbrev` to write.
(b) Or state a lemma for each branch, or for each ten steps, with its function written or named by an `abbrev`.
No help: `let v : Tf = _` in the type's place, or a stated goal alone.
Proofs that go backward, with the function solved from the goal, are not hit.
