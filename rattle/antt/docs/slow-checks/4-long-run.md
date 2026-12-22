# 4. One closed computation is too long or too big for one evaluation

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
One `refl` stops at the step limit or at the memory limit.
With the limit raised it ends, and steps and memory grow in proportion to the length of the run.
`E4Whole`, 2²⁰ steps of a machine: E 63, K 1,947,413, 244 MB.

**Why.**
The run is one task, and a task frees no value before it ends.

**First, four questions.**

1. Are both sides calls that should meet without a run?
   Then entry [5](5-order.md) or [6](6-attempts.md).
2. Does the cost grow faster than the run?
   Then entry [7](7-function.md): such a function is refused in the same words, and a cut buys nothing.
3. Need it be run at all?
   Where the function has a law, use it: with the law below applied level by level, `E4Doubling` proves the same fact in E 14,699, K 3,319 for the whole file.
4. Is it run more than once?
   That goes by where the `refl` stands.
   Give it a declaration of its own.

| `E4Place`, 2¹⁴ steps | E | K |
|---|---|---|
| the whole right-hand side | 80 | 32,867 |
| bound by a `let` | 65,635 | 32,867 |
| a `where` helper | 133 | 32,990 |
| in a clause that matches | 283 | 65,930 |

**Cure.**
Raise the limit, if the machine has the room.
Or cut the run into segments between states that are written down, prove each by `refl`, and join them by a law that is proved once, over variables.

```
split : (m n : ℕ) (s : St) → Id St (run (m + n) s) (run n (run m s))   -- the law
unfolding run ◌+◌
split zero n s = refl
split (suc m) n s = split m n (step s)

q : ℕ   -- a segment's length, behind a name
q = pow2 18

seg0 : Id St (run q s0) s1   -- a segment; antt nf finds its end state (entry 3)
unfolding q run step pow2 ◌+◌
seg0 = refl

half0 : Id St (run (q + q) s0) s2   -- a join: no line, so nothing is run
half0 = trans (split q q s0) (trans (cong (run q) seg0) seg1)

whole : Id St (run (pow2 20) s0) s1   -- the statement, unchanged
unfolding q pow2
whole = trans (split (q + q) (q + q) s0) (trans (cong (run (q + q)) half0) half1)
```

`E4Cut`: four segments of K 524,396 and 59 MB each; a join K 24, `whole` 61, the law 175.

**Price.**
A cut buys tasks that fit the limits, not fewer steps: the file's K is 2,098,037.
To find the states costs one more run.

**A state too large to print.**
`antt nf --shared FILE NAME` prints closed first-order data as the text of a module that keeps the value's sharing (`primer-goals.md` §3 says what it refuses).
Save the text as a module of the project, and use its `NAME` as the written state; a `refl` shows that it is the value.
`E4Shared`, a tree of 2⁴⁰ leaves: `antt nf` prints only a beginning; `--shared` says on stderr "printed as 10 definition(s); as a graph the value has 41 node(s)", and the `refl` takes K 101.
