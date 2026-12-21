# 9. A tactic's call is costly, or breaks off

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
"`simp` broke off", then "the call's work took more than 10000000 steps" (`TacticRefused`), or `terms` holds nearly all of E and look 1 has a large row "call of".

**Why.**
The work of one call, less the terms written inside it, may take 10,000,000 steps, and no flag raises that; `steps n` at the call's end does (`primer-tactics.md`, its first lines).
A call that finds no proof goes on with other means before it refuses, and pays for each (`primer-tactics.md`, its last section).
A call is a task of its own: it does not spend its declaration's limit, and gains nothing from what the text beside it has computed.
In a clause it is made once, and in a catch-all clause once for each case.
`simp` walks all that the goal unfolds to, not the goal as written, in every round.
Where what it looks for has a variable, and no dimension is in scope, `rw` does so only in the parts that hold the first one, or may take it from a path's type.

**Test.**
The row says how near 10,000,000 the call stands, and the refusal what it was deciding.
Replace the large term of the goal by a variable: a fall by orders of magnitude is the sign.

**Cure.**

```
simp17 : … → f (g17 f x) (h y) ≡ f (g17 f x) y   -- g17, an abbrev, unfolds to 2¹⁷ calls
simp17 f h e x y = simp e

over_variable : … (big y : ℕ) → f big (h y) ≡ f big y   -- (a) make the call in a lemma that takes the large term as a variable
over_variable f h e big y = simp e
by_lemma17 f h e x y = over_variable f h e (g17 f x) y

shut17 f x = g17 f x   -- (b) keep the term from unfolding: no abbrev, and not on the unfolding line

by_hand17 f h e x y = λ i. f (g17 f x) (e y i)   -- (c) write the term
```

`E9Tree`: E 12,067 at `g8`, 187,939 at `g12`, 6,003,440 at `g17`.
At `g17`, (a) takes E 355 and 118; (b), the goal over `shut17`, 408; (c) 120.

**Price.**
One more lemma, or a term to keep up by hand.

**What users have met** (known faults):

| what happens | way round |
|---|---|
| `simp` goes on for ever, or breaks off in one order of its list | take the looping equation out; list the one at the computed form first |
| `simp` on unary numbers, or over many unfolding calls | `simp` over plain variables |
| `simp S` pays for every member of a large `ruleset` | list what it used: `antt info FILE:LINE:COL` at `simp` prints that |
| `simp` or `search` walks a whole record of functions and proofs that stands as an argument | `rw` with all arguments, or `grind` |
| a tactic over a whole verification condition: steps outgrow the body | cut the proof, or split the function |
| one rule of `search` runs away before a later one would prove the goal | list the lemma that is meant; try `grind` |
| `search` with a long list or a large set pays for each entry | sets by domain; `grind` |
| `search` for `IsProp` can double under binders, where what it enters may prove a premise | `hlevel` |
| `search` computes each hypothesis in reach first, and one that computes long stops it | `unfoldable` in place of `abbrev`, or bind the hypothesis as `_` |
| a `cc` that refuses spends millions of steps | `grind`; bind an idle hypothesis as `_`; a lemma for each few calls |
| `assumption` or `hlevel` runs to the step limit beside a hypothesis on a long loop, `f 4000000000 j`, and a `first_of` stops there | `only`, or bind that hypothesis as `_` |
| `omega` stops at its budget | `grind`; list the lemma |
| `rw e` breaks off beside a recursion at a numeral that the `unfolding` line opens (a known fault) | `simp e h` or `cc`; or the `rw` in a lemma without that line; or a `where` function that takes the call as a variable |
| `grind` breaks off at a long computation, or in large records | a smaller `steps n`; name the lemma |
| entries of a list that are never applied still go to the kernel | take them out |
| a long closed computation inside a call nests too deep, or runs out of stack | state it as a lemma, or in a typed `let` outside the call; if the call still sees it, in the goal or in that statement, take `abbrev` off the function |
