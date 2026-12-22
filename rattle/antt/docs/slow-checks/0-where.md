# 0. A `where` block shares its function's task

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
A declaration with long `where` helpers is near the step limit, and no look says which helper is costly.

**Why.**
The declaration and all its helpers are elaborated in one task, under one step limit, and the report has one figure for them all.
To lift them saves nothing by itself: 8 and 32 helpers of eight uses of `trans` take E 1,403 and 5,165 under `where`, and E 1,536 and 5,976 at the top level; K is 70 and 238 against 167 and 623 (`E0Where`, `E0Section`).

**Test and cure, in one act.**
Lift the helpers, word for word, into a section over the variables that they use, and take look 1 again.
It then shows which helper is costly: ask the questions of that one.

**Price.**
K rises with each variable of the section that a helper does not use: 327 at 64 such variables.
`antt report --no-cache` names those variables, under `block_parameters.unused`.
A lifted helper is abstract, where a `where` helper unfolds with its function.
With `g n = h n`, a `refl` that computes `g zero` is refused under `unfolding g`.
It is admitted under `unfolding g h`, or with `unfolding h` under the signature of `g` (`E0Shut`).
A helper that is a lemma, used for its statement, needs neither.
