# Induction for scalar atomic invariants

Run `danger check even.dg --prove` with `z3` on the executable search path.
This example has two workers, each of which adds two to the same byte.

```rust
shared seq: u8 = 0;
proc worker[i in 0..2] { fetch seq += 2; }
invariant even: (seq & 1) == 0;
expect [] => pass;
```

The induction check establishes that the low bit stays clear after **any
finite sequence** of those additions, including when the byte wraps from
254 to 0. The explorer separately checks the two workers. Changing the
predicate to `seq == 0` breaks the induction step. Changing it to
`seq > 7` fails before a worker starts.

## What the checker accepts

Each state invariant compares one shared integer word, optionally masked
with `&` and a literal, with a literal on either side of `==`, `!=`, `<`,
`<=`, `>` or `>=`. Each word has type `u8`, `u16`, `u32`, `u64`, `i8`,
`i16`, `i32` or `i64`. Initializers, masks and update operands must be
in-range integer literals, optionally suffixed with the matching type.

Processes can use scalar loads, stores, swaps, fetch operations, strong
or weak compare-and-swap, and fences. The checker follows blocks and
`loop` bodies, including updates whose result goes into an inferred local.
It checks each invariant independently. It declines unsupported syntax,
including data-dependent operands, arbitrary Rust, arrays, assumptions,
multiple-word predicates and quantified formulas. Requesting induction
without a state invariant is an error. Without `--prove` this analysis
does not invoke Z3.

A supported `guarantees tv_...` identity can accompany the invariant.
Translation validation must first prove that identity independently.
Induction never assumes a contract. A remaining unsupported or unproved
contract makes the proof request fail.

## What a pass establishes

The compiler defines the complete predicate P once and passes it to
`danger_rt::engines::smt_induction::prove_inductive` in the fixed-width
bit-vector logic `QF_BV`. The runtime asks Z3 two separate questions.

1. Does any initial value violate P? It checks `x = initial ∧ ¬P(x)`.
2. Can a step break P? It checks `P(x) ∧ T(x, y) ∧ ¬P(y)`.

The transition relation T permits the word to stay unchanged or to take
the result of any written update to that word. Stores and swaps replace
the word. A successful compare-and-swap requires the expected old value.
A failed attempt leaves the word unchanged, including a spurious failure.
Reads, fences and other words' writes also leave it unchanged. Each fetch
uses the declared width. Addition and subtraction wrap, and ordering
comparisons use the word's signedness. This includes every successful
checked arithmetic step in the model. An induction pass alone says
nothing about overflow errors, deadlock, liveness or other properties.

Forgetting control flow allows extra transitions. A failed step can
therefore start at an unreachable value or use an operation that is no
longer enabled. The diagnostic reports failure of induction. A reachable
counterexample needs a separate execution trace.

A bounded run can pass while induction fails. Starting a `u8` at 1, one
addition of 1 leaves it positive. Yet the transition from 255 to 0
violates `x >= 1`, so that predicate fails the second check.

Each query needs its own `unsat` answer, completion marker, successful Z3
exit and empty diagnostic stream. Missing Z3, timeout, `unknown`, malformed
or incomplete output, and unsupported models leave the obligation unproved.

[FormalInduction.antt](../proofs/src/FormalInduction.antt), declaration
`from_runtime_queries`, proves the rule for arbitrary concrete states,
actions and projections onto a word. Assuming the initial condition admits
the start, every concrete step is covered by T, and neither query has a
witness, the predicate holds after every finite run. The Rust translation
and Z3's answers are trusted inputs to that theorem. Run `proofs/check.sh` for the theorem and
`cargo test -p dangerc formal::` with Z3 available for the translation
and live solver checks.

## Runtime SMT API

`danger_rt::engines::smt_induction::prove_inductive` checks caller-written
SMT-LIB terms in two separate solver contexts. The caller supplies a
faithful state encoding, a transition relation covering every step and
the same predicate over the current and next variables. The API cannot
infer that correspondence from the two strings.

The lower-level `run_z3` accepts a single query with a logic selection,
declarations, assertions, `(check-sat)` and an optional final `(get-model)`.
The supported syntax excludes quoted symbols, strings and comments.
A `sat` answer needs a complete model. Z3's `-model` option requests it
only when satisfiable. For `unsat`, the solver must exit successfully after
a single answer and a completion marker. The result is `Unavailable` for
unsupported syntax, missing evidence, solver diagnostics or `unknown`.
