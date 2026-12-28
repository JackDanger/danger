
What the antt lane's own tests say on main, with the checker rebuilt and the
bisect behind it, and what needs a decision before each test reads again.

## What breaks, where

`cargo test -p dangerc --test antt_integration` passes as 9/9 wherever
`live()` finds no `antt` binary, and shows four failures on a box that
keeps one built (the repo's own rattle/antt/target/release/antt):

- `real_kernel_checks_wide_constant_store_closure`
- `real_kernel_checks_masked_atomic_updates_and_reports_wide_limits`
- `real_kernel_rejects_false_base_and_wraparound_despite_a_permissive_solver`
- `refuse_project_changes_between_proof_and_explorer_publication`

`cargo test -p dangerc --test claims` fails
`an_accepted_overflow_settles_nothing_that_rests_on_it` the same way the
moment the checker binary is there (the LAG model's generated
`pair_all ... ≡ true` closers answer "TypeMismatch" in its checker).

## The bisect

A bisect of `real_kernel_checks_wide_constant_store_closure` between
93bf941d9 and 257a15a09 says **c9c26ac1** — "Let a pass of the MIR explorer
stand only for what it was compared on" — is the first bad commit. That
commit flipped the suite's check commands from `--explorer=mir` to
`--explorer=local`. Since it, these tests fail independently of the kernel
build (they were failing under the December 5.22 kernel and under the
December 28 rebuild alike).

## The mechanism

- `check --explorer=mir --prove` runs the formal analysis before the
  explorer, so the AnTT lane answers first and a wrong byte-update lemma or
  a read of a stop gap fails the run as `refused` before the explorer speaks.
  That is the evidence order these tests were written for.
- `check --explorer=local --prove` explores first; `search::with_proof`
  skips the proof where the early exploration breaks a claim
  (`search.rs:419`), so the lane never answers on a model whose explorer
  already broke it. For those tests the local part never reaches the kernel:
  verdicts come back `fail 1` where the assertion waits for `refused 3`.

So with the turn of the default the lane's tests cover a different order
than the one that removes nothing; and a genuinely wrong model keeps its
proof lane quiet.

## What the fixes need, by which test

1. To catch the kernel report again the way those tests are written, they
   want `.cmd_with("--explorer=mir").arg("--prove")` in the
   `p.prove(...)` of those four. The `cmd()` default (--explorer=local)
   covers everything else they assert.
2. `real_kernel_checks_masked_atomic_updates...` runs a stub z3 whose
   current protocol answer the newest prover declines with "unexpected z3
   answer: unsat" — the stub's answer shape or the prover's gate has moved
   since the stub said "unsat" at face. Which is careful is jack's side:
   either the stub script gets the answers the run asks for, or the prover
   should tell what it wanted.
3. The LAG-generated lemma `pub closure_N : pair_all 256 256 step ≡ true`
   with `= refl` proves inside the checker run from the staged bytes by
   hand (`modules_with_errors 0`), while `danger check --prove` reads the
   same bytes to a `TypeMismatch`. The check run feeds the checker more than
   the dumped files do, so the delta is in what `Checker::run` stages, and
   that delta should be the place to read before anything else about the
   TypeMismatch decides.
