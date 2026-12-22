# 7. The function does more work than it has to

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
An evaluation (a fact by `refl`, a checker that is run in a type) grows faster than the work that the function has to do on paper.
At a limit it reads like entry [4](4-long-run.md), or ends out of stack.

**Confirm it.**
State the same fact at sizes n, n + 4 and n + 8, take look 1, and hold the steps against the calls that the function must make.
A run of 2ⁿ machine steps that costs 2ⁿ is not this entry; a walk over a list of n that costs 2ⁿ is.

**What is not the cause.**
An argument, a constructor's field and what a `let` binds are computed when something first reads them.
So two recursive calls handed to something that picks one cost what the one costs (`E7Open`: K 87 at a list of 24; by an `elim`, a `let` or a function, 77 to 91), unused fuel costs nothing (`E7Fuel`), and so does a field that nobody reads (`E7Field`).

**Known faults:**

| what happens | way round |
|---|---|
| `f (suc n) a = f n (f n a)` can cost 2ⁿ, in E or in K, if the base case is a folded call | write the base case by clauses |
| a recursion through an indexed value that `subst`, `rw` or `coe` has moved | build the value by recursion, or keep it abstract |
| the check that an implicit argument is determined computes a large unary number | make the argument explicit |
