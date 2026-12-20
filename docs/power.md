# Is Danger more powerful than Rust and Rattle?

This page states what "more powerful" means for Danger, and gives for each part of it either a
machine-checked proof, a check anyone can rerun, or a plain statement that it does not hold yet.
A reader should be able to tell which is which from every line.

## What the claim means

Danger is more powerful than a language L when four things hold:

1. **Conservative.** Every L program is a Danger program, with the same meaning.
2. **No guarantee lost.** Every property L checks at compile time, Danger checks too.
3. **Strictly more.** Danger states and checks properties of concurrent programs that L cannot,
   and so refuses programs L accepts that are wrong by their own stated properties.
4. **No speed lost.** Danger programs run as fast as the same program built by L.

## Against Rattle

| Part | Holds? | Evidence |
|---|---|---|
| Conservative | Yes, for the grammar and the library | The fork adds only contextual words, each behind a parser test (`at_shared` and its kin), and the parser theorem (`//compiler/syntax:syntax_test`) is rechecked with every addition. `scripts/conservative.sh` compiles all seven Rattle library crates with upstream Rattle and with the fork and finds byte-identical MIR (6.5 MB). The back ends are byte-identical to upstream by rule ([rattle-fork.md](rattle-fork.md)). |
| No guarantee lost | Yes | Danger inherits Rattle's front end, borrow checker, proofs and back-end theorem unchanged. |
| Strictly more | Yes | See "The separation" below. Rattle has no processes, mailboxes, temporal properties, fairness or refinement, and runs `relaxed` as acquire/release. |
| No speed lost | Yes | The Rattle back ends are Rattle's own. The LLVM back end adds a second route, not a replacement. |

## Against Rust

| Part | Holds? | Evidence |
|---|---|---|
| Conservative | **No.** Only for the Rust dialect Rattle reads | A `.rs` file that avoids unwinding, `union`, `repr(packed)`, procedural macros, build scripts and `asm!` compiles unchanged. Programs that need those do not compile. Each gap is a row in the ledger in [syntax-v3.md](syntax-v3.md). |
| No guarantee lost | Yes, with one soft spot Rattle names itself | Ownership, borrowing, lifetimes, `Send` and `Sync` are checked. Rattle's borrow checker follows each loan path by path, so it also accepts the conditional-return borrows rustc's NLL refuses (Rattle's GUIDE, "Borrow checking"). Rattle's threat model (`docs/THREAT_MODEL_DETAILS.md`) says some `Send`/`Sync` bounds are refused by a trusted test that reviews have broken before; a program's verdict link catches the rest. Overflow and bounds checks stay in every build, where Rust's release builds drop overflow checks. |
| Strictly more | Yes | See "The separation". Rust can state none of the properties Danger checks, and offers no way to check `Relaxed` code. |
| No speed lost | Yes where contention dominates; **not yet** for CPU-bound code | The MPMC queue built from `examples/mpmc_queue.dg` runs within 10% of `rustc -O` on all three native back ends (numbers in [README.md](../README.md)). On CPU-bound integer code, Danger's always-on overflow checks cost what `rustc -O` with overflow checks costs. Closing that gap without changing the meaning needs proofs that remove the checks ([llvm-backend.md](llvm-backend.md)). |

## The separation

Every program below is compiled without complaint by `rustc -O`, by Rattle's compiler (as an
unproved build, since none of them carries Rattle contracts) and by the LLVM back end, and every
one breaks the property its file states. `danger check` finds each break and prints a replayable
counterexample. `scripts/separation.sh` reruns the whole table.

| Program | Bug variant | `danger check` finds |
|---|---|---|
| alternating_bit | `ignore_bit` | an out-of-order delivery, 3 steps |
| alternating_bit | `any_ack` | an item acknowledged before delivery |
| epoch_reclamation | `lag_one`, `load_before_pin`, `skip_stale` | a reader using freed memory |
| mpmc_queue | (the published queue) | a consumer reading a slot before it is written |
| mpmc_queue | `crossbeam_fix, publish_first` | the same, with the fix undone by reordering |
| paxos | `propose_own`, `first_promise` | two different values chosen |
| peterson | `bug` | two processes in the critical section |
| termination | `no_blacken`, `no_counters` | termination announced while work remains |
| termination | `never_whiten` | a fair run that never detects termination |

## The proofs behind the checker

A "pass" from `danger check` is only as good as its checker. The facts it rests on, checked by
AnTT in CI ([proofs/README.md](../proofs/README.md)):

- **Reduction** (`Reduction.antt`): exploring whole `(R|N) L*` steps reaches every state that
  fine interleavings reach.
- **Commutation** (`Mailboxes.antt`, `Locks.antt`): sends and unlocks are left movers, which is
  why they may join the step before them.
- **Memory orderings** (`AcquireOrder.antt`, `LoadBuffering.antt`): on ARMv8, acquire loads rule
  out every load-buffering cycle, so the AArch64 lowering of `relaxed` gives only executions the
  checker explores. A stronger ordering only removes executions.
- **Races** (`Races.antt`): the prototype's partial happens-before tracking reports every race
  the full relation has.

## What is not proved

These are trusted, and each is named here so nobody mistakes it for proved:

- Coarse steps and states partway through a step, and the tie from the proved abstract events to
  Danger's whole state (listed in [proofs/README.md](../proofs/README.md)). `danger test` runs
  every expectation in both atomicity modes as a cross-check.
- That the prototype's step semantics is an instance of RC11, which its DRF-SC refusal relies
  on.
- The LLVM lowering (about 4,900 lines of Rust), LLVM, lld and the C runtime. They are tested
  against Rattle's back ends and its MIR interpreter by `differential.sh`, not proved.
- The explorer itself.
