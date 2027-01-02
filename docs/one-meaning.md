# One meaning

What a Danger program means was written down many times: about a dozen partial expression parsers, as many
token scanners, three rules for the type of a literal, a dozen evaluators of operators, three lists of a
process's steps. Each was right when it was written. Where two of them differed, `check` passed what
breaks, `prove` proved what is false, or a release build computed something else. A second cause gave as many
false proofs: what a proof rests on was kept beside the result, where a consumer could drop it, or a question
was never asked at all.

This is the plan that ends both, and the rules that hold meanwhile.

## What we build

| Part | One definition | What stays separate, as evidence |
|---|---|---|
| Proof results | One module makes every question of a proof and alone closes them. Only a result with no open question and no condition counts as proved | The saved-proof check with another solver |
| Operators, casts, methods | One list of what can go wrong with each | How a word is computed, and when it goes wrong: numbers in the interpreter, terms in the prover |
| Syntax and types | One tree with positions and one typing rule, for every reader | The interpreter's own parser, which may refuse a result and never give one |
| Steps of a process | One graph, which the search and the prover walk | Plain runs of the same program |

rustc is the judge outside. Every operator, cast and method is compared with it on every pair of 8-bit
values and at the edges of wider types, and so are random programs, which test precedence, literal types
and order of evaluation on text as a user writes it.

Two evaluators remain, one for values and one for terms. Sharing them would hide a mistake from both, and
their disagreement is how most of the known faults were found.

## Order of work

Each step ships alone, leaves the tool working, and is compared old against new before the old is deleted.

1. **Known faults.** Each has a test that fails without its fix (`tests/one_meaning.rs`, `tests/spec_induction.rs`).
2. **The referee.** rustc against the interpreter, the compiled checker and the prover. *Done when* reverting any
   fix of step 1 that concerns operators, types or order makes it fail, its own counts of cases, panics and
   refusals are asserted, and it runs on each push in under five minutes.
3. **Proof results, and the step lists compared.** One obligation for the start, each step, case, cover and place that may
   panic, overflow or that the proof does not read. What must be asked is listed from the program's steps, cases, places and
   claims, by code other than what asks it, and the two are compared at the end: a module that closes questions cannot see
   one that was never asked. The search's list of steps is compared with the prover's for the same reason, by line, text, label
   and successor, with the known differences named.
   - A claim with an open obligation is removed, then all that rested on it.
   - A result is made with every kind of condition given: no default, and no way to leave one out. Two results joined have
     the conditions of both.
   - Each step is asked once whether its hypotheses can be met at all. A proof from ones that cannot says so.
   - Exit 0, receipts, `is proved` and the record for `--assume` take only what has no condition left.
   - The name of a question does not depend on what was searched before it.

   *Done when* each known false proof is refused or conditional in text, JSON and exit code, no other verdict changes
   unexplained, and dropping any one condition inside the module makes a test fail.
4. **The same for contracts** of Rust functions, which have a path of their own today.
5. **One operator list.** One family per commit. *Done when* the solver is asked the same questions byte for byte.
6. **One tree for the small readers,** and a list of files that may look at tokens, which only shrinks.
7. **One typing rule,** first in the shadow of the old ones, then written into the checker that rustc compiles, then in the prover.
8. **One graph per process,** the search first.
9. **Count.** Only if the faults found since step 2 call for it, go further.

Steps 2 and 3 come first because they stop false results, whatever becomes of the rest.

`scripts/bench-prove.py` runs before and after steps 3, 5, 7 and 8. A step that makes the proofs of the examples more than 5%
slower is not finished.

## Rules from now on

- No new reader of raw tokens where a parsed expression will do, and no new evaluator of operators.
- What a part does not support it refuses, with the line and the reason. It never guesses.
- A new operator, method or statement comes with its case in the referee.
- Work on the prover's large files goes in small changes that land within a day.

## What this does not catch

A wrong rule in the one place that is shared and that rustc cannot judge: the order of messages, weak memory, fairness,
and `Int`, `forall`, `old` and `at` beyond cases with known answers. Those need cases written by hand.
