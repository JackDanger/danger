# 6. Two calls of one definition are unfolded instead of compared

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
One definition stands at the head of both sides, the terms are small, and the check runs long.

**Why.**
Two calls of one definition are first compared by their arguments, within an allowance; if that fails, both are unfolded, and what lies beneath may be long to compute.

**Test.**
Look 2's `body` lines reach far beneath the statement.
No fall under the cures below?
Take entry [5](5-order.md)'s test.

**Cure.**
(a) Leave what is long to open off the `unfolding` line, or take `abbrev` off it: its two calls are then compared by their arguments.
(b) Open a wrapper on each side by a lemma over variables.
(c) Prove the equation level by level, by congruence, so that each comparison is short.
If a blank stands in the two calls, write it.
