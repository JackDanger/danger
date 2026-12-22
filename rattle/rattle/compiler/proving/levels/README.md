# Levels in bodies

Headers say at which universe levels their types and bounds stand. This crate infers the levels in bodies, after type checking, which ignores them. It isn't trusted: AnTT checks each term that cites a level.

## Rules

1. **Each position has an unknown,** unless the source writes its level. That covers the types of variables, each call, and each witness.
2. **Types that meet have equal levels,** and a witness has those of the bound that it meets. No type is lifted to a higher level.
3. **An equation `?a + n = E` decides the unknown `?a`.** Other equations wait until their unknowns are decided.
4. **A closure has one level,** which its uses decide. A function and all of its closures are solved together.
5. **What nothing decides is the logic's level.** But a function uses itself and its block at its own levels.
6. **Bounds are checked last.** A number in a body may be above the written bound on the logic's level, since the theorem then assumes it.

`statements` evaluates the types, so inference sees them as the proof generator does. A type that no proof can mention adds no equations.

An `async` block has no unknowns yet, so what it captures and returns has to be at the logic's level. An `async fn` has no such limit.
