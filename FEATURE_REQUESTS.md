# Feature requests

Where Danger works but could be better. Read this before you start on a feature, and add to it
when you finish one.

## Invariants

Per Jack, 2026-12-26. Every change keeps these or moves toward them. A request that breaks one is
turned down, however useful it is.

1. **Danger is very fast to use.** Nobody, person or agent, waits on it without a reason.
2. **The fast build takes under 100 ms** from an edit to a program that runs.
3. **The release build is of release quality and hyper-optimized**, and is itself reasonably fast
   to make. Its programs are never slower than what `rustc -O` makes of the same source.
4. **Danger is a strict superset of Rust and of Rattle.** Every program that either accepts, Danger
   accepts, with the same meaning.
5. **Danger works on every architecture, eventually.** Nothing new may assume x86-64 without a way
   for another target to supply its own.

Where one does not hold yet, the gap is a request below.

## How to use this file

- **Before a feature:** read the requests in its area. Take one on if it fits the work.
- **After a feature:** ask what would make it more powerful, faster or easier to use. If you will
  not do that now, add it here in the same push. "Done" and "could not be better" are different.
- **An entry** goes under its area as `- **What to have.** What happens today, with evidence: a
  command, file or measurement. What done looks like.` Keep it under six lines. Say `not measured`
  or `not reproduced` where that is so.
- **Search first.** Extend an entry that covers yours.
- **When it ships, delete the entry** in the same commit. Git keeps the history.
- **A wrong result is a bug, not a request.** Fix a false proof, a miscompiled program or a missed
  failure now, or tell Jack.

## Requests

### Fast build

- **Under 100 ms for real projects.** The README's 20 ms rebuild is for a small program. Measure an
  edit in a large Cargo project, such as gzippy, and in a package with `.dg` modules. Done when a
  benchmark in CI holds both under 100 ms.
- **A `.dg` edit in under 50 ms.** On a small model `check` and `run` take about 0.1 s after an edit. Of
  that 40 ms is `rustc` reading the generated Rust, and the rest its code generation and the linker. Generate
  less Rust, link faster, or build with the fast back end.
- **Audit without the optimizer.** `danger audit` builds an optimized checker for the breaks that its
  unoptimized one leaves open, about 1 s after an edit. Done when it goes on with the first one while that is
  sooner, as `search::Checker` does.

### Release build

- **Use every proved fact.** `build --prove --release` gives LLVM proved number ranges only
  (`crates/dangerc/src/facts.rs`). "Only one writer", "this lock is held" and "this index is in
  range" could remove atomics, locks and bounds checks. Done when a program runs measurably faster
  for each kind of fact.
- **Check the optimizer on every back end.** `flow.rs` and `reduction.rs` are tested through rustc.
  Their output through the LLVM and Rattle back ends is not tested.

### Superset of Rust and Rattle

- **Every crate builds unchanged.** `crates/dangerc/src/cargo/patches.rs` edits the source of
  listed third-party crates so that they build. Each patch marks a Rust feature Danger lacks. Done
  when that table is empty.
- **Unwinding on every back end.** `panic = "unwind"` works with LLVM only. The others refuse it.
- **`panic!("text")` carries a `&str`.** With the LLVM back end its payload is a `String`, so a
  `downcast_ref::<&str>()` that works under cargo finds nothing.

### Every architecture

- **Share more stack slots in the ARM64 back end.** `backend/arm64/src/homes.rt` shares them among
  variables of more than 64 bytes. The compiler's frames still average 2.2 KB and reach 158 KB. Variables
  that `promote` left out of a register, and those of a coroutine, still have slots of their own. Done when
  `tools/stack-depth` bounds the ARM64 compiler too.
- **Say in the program that the stack ran out.** `danger run` says so, but a program started directly ends
  in a bare `Trace/breakpoint trap`. On ARM64 a panic ends in the same trap, after its message. Done
  when the runtime prints it.
- **Run on real ARM hardware.** AArch64 output has run only under `qemu`, which orders memory as
  x86-64 does, so no test has seen ARM's weaker ordering (`docs/power.md`).
- **More targets.** Only x86-64 and AArch64 are supported. Name what a new target must supply, then
  add RISC-V as the test of that list.

### Checker

- **Every child ends with its `danger`.** A checker follows `danger_rt::lifeline` and stops within
  milliseconds of its `danger` ending (`crates/dangerc/tests/lifeline.rs`). Z3 under `danger prove`
  runs on to its `-T:` guard, up to 600 s; the Go backend's checkers run on; on Windows there is no
  lifeline. Not measured. Done when each ends within a second: a job object on Windows, and the
  pipe or a small wrapper for Z3 and Go.
- **Two checks of one file run side by side.** `drive` holds the crate's `.danger.lock` for the whole
  check (`main.rs`, `home::lock(&source.crate_dir)`), so a second `danger check` of the same file prints
  "Waiting for another Danger build" until the first one's search ends, for hours on a large model.
  Done when the lock covers only building the checker and writing the cache.
- **Judge programs that use `relaxed`.** Both explorers refuse correct code that hands over
  `relaxed` data through a release and acquire pair. Done when the MIR explorer runs `relaxed` as
  the memory model defines it.
- **Try weaker orderings in `danger audit`.** It breaks everything except memory orderings, and only
  says that it skipped them.
- **Forget a variable when its block ends.** `danger audit` calls a break a gap if only a finished loop's
  counter differs (`break_backend_unguarded_fp0_5` in `examples/postgres_fastpath.dg`, which has to
  accept it). `danger check` counts such states apart too. Done when that `accept` can go.
- **Break nested locks one at a time in `danger audit`.** Leaving out the outer of two nested locks can be
  called no difference, because the inner block runs as one step.
- **Change more of a decision in `danger audit`.** It moves `<`, `<=`, `>` and `>=` by one, and leaves out an
  `if`. It does not turn `==` into `!=` or `&&` into `||`, or change a `match` or a condition in a claim.
- **Audit large models.** 52 of 62 breaks in `postgres_lmgr` and 50 of 62 in `postgres_group` stay
  undecided within the memory bound. `postgres_releaseprocess` leaves 3 unless it gets
  `--max-states 1600000`. Done when plain `danger audit` decides every example.
- **Audit projects and unwinding models.** `danger audit` takes one `.dg` file. It refuses models that
  unwind, and does not break Rust code that only the MIR explorer checks.
- **Compare groups of three in `danger audit`.** It compares what two processes know together, and all
  of them. A break that only three of four or more processes show together is counted as no difference.
- **Always suggest a claim.** `danger audit` checks one line to add for most gaps. For some it finds
  none and only says where the values differ. Done when every unnoticed or unread break of the
  examples, with its claims removed, gets a line that closes it.
- **Audit in `danger test` without `rustc`.** A new small model pays about 0.5 CPU-seconds for it,
  nearly all of it the build of the broken programs. The interpreter asked for above would serve both.
- **Let more passes of the MIR explorer stand.** `danger` refuses each one, as no released toolchain has
  passed the comparison in `crates/dangerc/tests/mir_agrees.rs`. After that, `crates/dangerc/src/covered.rs`
  lists what stands: not functions, monitors, `lemma`, other types than `u8`, liveness or `fetch` beside a lock
  or a mailbox, orderings of mixed strength, or unwinding, which has no other checker. Done when the random
  programs have each of them, 2,000 fresh ones end without a wrong pass, and the list names them.
- **Read shared words in `aux` code in the MIR explorer.** `aux { assert!(x != 2); }` over `shared x: u8`
  ends in ``nothing named `x` is in scope`` with `--explorer mir`, and the local checker runs it. The lowering
  (`rattle/rattle/compiler/syntax/expand/src/danger/body.rt`) reads shared words only in claims. Done when the
  comparison no longer refuses such programs, about one in nine of those with locks.
- **Read claims about messages in the MIR explorer.** `sent(..)`, `received(..)`, `waiting(..)` and
  `forall M in sent` stop the lowering with "expected another token", so `examples/two_phase_commit.dg`
  and `examples/termination.dg` get no verdict from `--explorer mir`. Done when both do.
- **Follow a local through `&mut` in the MIR explorer.** Only a `let` at the top of a process and plain
  assignments record a local, so `unseen.rs` refuses a pass of a claim whose local changes otherwise.
  Done when such a claim gets a verdict.
- **Check a model whose Rust code keeps state in a `static`.** `danger check`, `test` and `prove` refuse
  it, and only `--explorer mir --fine` gives a verdict. An atomic `static` could count as `shared` state.
  Done when the local checker finds the failure in the test
  `state_that_only_rust_code_knows_is_never_passed_over` in place of refusing the program.
- **Find hidden state while checking.** `hidden.rs` refuses a changeable `static` by its words, but files,
  the environment, a dependency's statics and leaked pointers go unnoticed. Running the same step twice
  from the same state and comparing the results would show them. The cost is not measured. Done when a
  model whose step reads a counter in a file is refused, and small models check as fast as today.
- **Find every failure in one run of the MIR explorer.** The local checker goes on past a failure
  and gives each broken claim a trace. The MIR explorer stops at its first, so an agent needs one
  run per bug there.
- **Settle more past a panic.** Once a step panics or overflows, no other claim is settled, even one
  about words that the panicking process never writes (`crates/danger-rt/src/check.rs`). Done when
  such a claim is `checked` in the same run, with a proof that this is sound.
- **Name every word that keeps a search from ending.** A cut search looks at one deep run for one
  growing word (`growing` in `crates/danger-rt/src/check.rs`). With three independent counters it
  names none and suggests a larger `--max-states`. Done when it names each word to bound.
- **Give a process a local array of more than 32 elements.** `let s: [bool; 40] = [false; 40];` that lives
  across a step ends in Rust's `[bool; 40]: Default is not satisfied`, though the program is valid.
- **Answer an agent in fewer words.** One round of `test`, `audit` and `prove` with `--json` on a model of
  70 lines printed about 40 KB. A `--brief` form could give each claim's outcome and `next`, and leave
  traces and states to a second call.
- **Show Danger's own errors for whole projects.** A type error in a project check can still point
  at generated Rust (`crates/dangerc/src/cargo/checkers.rs`).
- **Say when a break only takes behavior away.** `danger audit` calls a broken program the same if it
  reaches nothing new. With `proc a[i in 0..2] { loop { let mine: u8 = fetch t ^= 1; } }` it reports
  that dropping the `fetch` makes no difference and says STRONG, though `t` then never changes. Done
  when shared values that an endless program no longer reaches are reported, with a `property` that
  notices.
- **Settle every claim past the first break.** After the first broken invariant the local checker
  searches only about 20,000 more states, and every claim it has not broken by then is `unchecked`
  (SharedMergeTree `shapes/retire_at_cover.dg`, `--variant no_fence --model grow`: `space` broken, the
  other 9 claims and 24 slack claims "unchecked ... stopped after 20000 states"). So one variant's breaks
  take one model copy and one run per claim. Done when `--max-states` bounds the search after a break too
  and claims are settled up to it, or `danger check --only CLAIM` checks one claim of the file.
- **Explore a choice without keeping it.** A process local that holds a `choose(..)` value is part of
  the state until it is overwritten, so a model with several looping actors that each choose first ran
  past 50M states (`retire_at_cover.dg`, first form). Folding every actor into one `world` process with a
  single `choose(0..63)` per step brought the default to 428,659 states. Done when a value chosen and
  read in the same step is not stored, and dead locals are dropped at each step.
- **Switch a claim on or off by variant.** A design comparison whose variants change what a
  budget should be has to restate the claim under another name and `accept` it elsewhere. Done when
  `invariant [v] name: ..;` holds only in variant `v`.
- **Finish checking a `spec` whose actions are unbounded.** A standalone `spec` with an action
  that can always fire never ends, so `part_lifecycle_design.dg` adds a guard only to stop it.
  Done when the explorer bounds a spec by the implementation it is refined from.

### Prover

- **Read a long output array at a symbolic index.** A claim that reads `out[J]` of a `[u64; 529]` step
  result for a param `J` ends in z3 "gave up" (SharedMergeTree step functions), so the claim is unrolled
  over literal `j` by hand. Every literal index proves since `BIT_BLAST` expands selects of stores. Done
  when the symbolic read proves as fast as the unrolled claims.
- **Kill mutants of a step function in seconds.** A downstream mutation run takes about 19 s per mutant
  per job, and one step-function module has about 5,000 mutants: hours per module. Reuse one z3 context
  across mutants (`push`/`pop` of the changed step only), and skip mutants of code outside every claim's
  cone of influence. Not measured here. Done when such a module mutates in minutes.
- **Prove one claim of a file, with the lemmas it names.** One fixed work budget (`BUDGET` in
  `formal/control/mod.rs`) is shared by every claim of a run, and the 37 claims of
  `retire_at_cover.dg` spend it together; each one proves in about 30 s in a copy of the file that keeps
  only it and its lemmas, so `shapes/retire_at_cover_prove.py` writes 37 copies. Done when
  `danger prove --only CLAIM [--assume LEMMA..]` proves a claim from the others, and the soundness of
  the set (each assumed lemma proved in its own run) is checked by `prove` itself.
- **Prove built-in claims of a large model.** In every one of those 37 runs `panic`, `overflow` and
  `deadlock` end "the search for helper facts spent its work limit", even when the run's own claim needs
  no fact, so every proof stays "up to the first integer overflow". Done when the built-ins of such a
  model are proved from the declared lemmas, or prove with their own budget.
- **Decode a choice with `/` and `%`.** One `choose(0..140)` decoded as `act % 4`, `act / 4 % 3` made
  z3 give up on every claim across that step; the same choice decoded by comparisons
  (`if act < 27 {..} else if act < 29 {..}`, `x = act - 27`) proves (`retire_at_cover.dg`). Done when
  division and remainder by a literal lower to a bounded case split.
- **Prove a big step.** One `aux` block with all of the actions of a model made z3 give up; the same
  actions each behind its own `load` (one step each) prove. Done when a step's query is split by its
  branches before it goes to z3.
- **Keep subtracting ghosts linear.** `mops + owe <= credit` with `owe -= 9` at a step where
  `owe == 9 * (pend + pin) + intents` is a lemma made z3 give up; with increment-only ghosts
  (`owed += 19`, `repaid += 9`) `mops + owed <= credit + repaid` proves alone. Done when an
  unsigned subtraction guarded by a lemma's lower bound proves like the addition it replaces.
- **Prove that `mpmc_queue` delivers.** Its saved proof covers the order of its positions for every
  size, up to the first integer overflow. It says nothing yet about each value arriving once.
- **Prove the other five claims of `postgres_fastpath`.** `check --prove` proves `slot_counts` and
  `strong_counts_calm`, and the rest spend their work. `strong_count_justified` indexes the two
  cells of `strong_held` with `p < BACKENDS`, so it needs `constraint BACKENDS <= 2`. With that
  it still spent its work. What it lacks is likely, not tried, that a backend between raising the
  count and dropping it has its partition in `strong_held`.
  Done when a query encodes only what its claim depends on and the example has a saved proof.
- **Check a saved proof about messages in seconds.** `danger prove --check` took 25 s for
  `examples/two_phase_commit.dg` and 52 s for `examples/termination.dg`, where the full search took 84 s
  and 66 s, on a busy machine. Done when a query encodes only the messages that its step sends or reads.
- **Save facts about who sent a waiting message.** The search can use the sender of a message that waits
  in an `unordered` mailbox, but no claim can say it, so `danger prove` saves nothing for such a proof.
- **Prove facts about locals that hold an `enum` with fields.** With `state: Mood` and
  `Mood::Busy { n: u8 }`, a claim that a sent `bad: state != Mood::Idle` is false is `checked` and not
  `proved`, although `state` never changes.
- **Carry every settled claim to the next.** When all claims together are too much, each gets a part
  of the work, and one that needed no helper fact is assumed for those after it, proved again beside
  them. One that needed facts is not carried. Done when it is, with its facts, and `given` names it.
- **Guess cells of short arrays at a local index.** The search does not try `flag[p[a].k]` when
  `flag` has a literal length, so such a proof stays at one size unless the fact is given.
- **Count over words of any width.** `forall j in A..B { exists a in 0..N { .. } }` needs `u64` words,
  `==` and conditions on positions alone, so a `u32` ticket lock gets none. Done when any width and any
  condition on the process that holds the number works.
- **Count the processes that a filter on locals picks.** `(0..N).filter(|i| p[*i].t == 1).count()` is
  proved only at the model's `N`, because the engine keeps a count of positions and nothing else. Keep
  one for a filter that reads the locals of its own process.
- **Let `danger prove` think of counts itself.** The built-in claims are tried with a count of the
  processes between two counters. The search for the declared claims uses only the counts that a claim
  or a fact names, so another waits for
  `--try '(0..N).filter(|i| p[*i].at("STATEMENT")).count() as u64 == WORD'`.
- **Refute a fact that names a position.** A run that breaks `p[a].at("STATEMENT")` is reported as
  `not_confirmed`, because the explorer reads labels only. Done when the replay reads both.
- **Decide pure claims that multiply.** A claim about params alone is one query, but Z3 stalls where two
  64-bit params are multiplied: `A.wrapping_mul(B) != 9223372036854775783` for factors below 2^32 ends
  undecided at the work limit. Done when such a claim is split by the high bits of a param, or goes to
  a second solver.
- **Find the helper facts of a ticket lock faster.** `check --prove` on a `u64` ticket lock with any
  number of processes takes 6.5 s without a saved proof and 1.8 s with one. The search for the facts
  of `mutex` is 4.4 s of it. Done when the first run takes 2 s.
- **Prove programs that search a range they load.** `(0..v).any(..)` in a step, or in a claim under
  `==`, a cast or a `let`, is refused, and with it every claim of the file. In the soundness fuzzer
  that stops 80 of 900 programs. Done when a step takes both outcomes, each with what it implies.
- **Look further for a witness.** For `exists` over a range that is not literal, a proof tries only
  the cells that the step names. It says so when it fails, but not which cell it lacked.
- **Search for the facts that built-in claims need.** `panic`, `overflow` and `deadlock` are proved
  from fixed guesses and the facts that the declared claims needed, in `formal/control/infer/builtin.rs`.
  Work back from the step that is stuck, as for a declared claim, and save those facts in the `.proof`.
- **Lower `!(a && b)` to AnTT.** `check --prove` proves `invariant claim: !(y <= 0 && x < 0);` in
  `shared x: u8 = 2; shared y: u8 = 0; proc p { store x = 1; } proc q { store y = 3; }`, and then ends
  in `REFUSED` because `antt` cannot lower the `&&` inside. Distribute the `!`, or report the gap
  without a refusal.
- **Prove the built-in claims beside messages and sets.** `two_phase_commit.dg` proves its declared claims
  and leaves `panic`, `overflow` and `deadlock` open, as does any program with a mailbox or with a set as
  `aux` state. Read each step's sites at every message it can take, and decide when a `receive` can go on.
- **Prove `leads_to` for every number of processes.** `peterson.dg` settles `no_starvation` by
  search, for the model's values only. Rank the states under weak fairness.
- **Show more overflows that need billions of steps.** The engine follows one process that repeats a
  loop, in programs without arrays or weak orderings. Two processes that take turns, or a counter in
  an array, leave `overflow` unproved.
- **Replay a run by its own steps, without a compiler.** Before the prover calls a run real, the
  explorer searches 100,000 states at the run's params. The first time that compiles a checker, which
  added 2.5 to 8 s to `danger prove` on a machine at load 40, and under 1 s after. A run that lies
  deeper leaves the claim `unproved` though it is broken, as with five free counters and `a < 40`.
  Done when an interpreter that shares nothing with the prover takes the run's own steps in 10 ms.
- **Say which params a limited proof covers.** The ticket lock's `exclusion` holds for
  `N <= 4294967296`, and the text report says "the model's values". Only the JSON `reason` has the limit.
- **Prove fine-grained runs that use locks or mailboxes.** `check --fine --prove` withdraws proofs
  for them, because a proof joins an unlock to the step before it, and also a `send` where
  `crates/dangerc/src/moments.rs` finds that nobody can tell. Done when the proof counts.
- **Explore a file no further for its lemmas.** A lemma about messages makes each `send` a step for
  the prover and for the explorer, which never judges a lemma. `check examples/termination.dg` took
  114,707 states and 2 s without that, and 635,298 states and 12 s with it. Done when the explorer
  takes the steps that its own claims need and both still agree on transitions.
- **Notice that a loop runs at least once.** `moments.rs` follows a `while` as if its condition could
  fail at once, so `examples/paxos.dg` gets steps it does not need: 6,855,668 states, not 4,725,817.
  Done when the count is back.
- **Prove that no transfer waits for ever in a long array of locks.** An array of up to 8 locks has a
  known holder for each. In a longer one, or one whose length is a param, `deadlock` stays open.
- **Follow a second name for a mutable reference.** `let s = r; *s -= 1;`, where `r` is a lock's data or
  a `&mut` parameter, is refused by name. So is `let (from, to) = if down { (high, low) } else { (low, high) };`,
  the natural way to write a transfer between two locks.
- **Guess facts about a process's own long arrays.** `let s: [u8; 20] = [0; 20]; store a = s[0];` never
  makes `a` other than 0, but the search tries no fact about an array of more than 16 elements, or of
  a length that a param gives, unless a claim names it.
- **Read `server.seen` alike everywhere.** `danger prove` takes `server.seen` as the local of a set with
  one process, and `danger check` refuses it and asks for `server[0].seen`.
- **Prove Paxos.** `examples/paxos.dg` with 23 lemmas about its messages spends the work limit at
  three acceptors and two proposers. It is stuck at the acceptor's handlers: the solver does not settle
  that `votes.iter().all(|(b, _, a)| *b <= acceptor[*a].promised)`, and that another value voted for at a
  lower ballot can no longer win, survive them, and spends two thirds of the limit there. Done when
  agreement is proved for every number of ballots, and the example has the lemmas.
- **Prove what depends on the order of messages.** A proof lets messages in an ordered mailbox
  overtake each other. After `send A; send B` to a default mailbox, `check` settles that B is not
  received first, and `--prove` does not. Done when a proof knows which of two messages from one
  sender waits first.
- **Prove protocols for any number of nodes.** With mailboxes the size of every process set stays at
  the model's value. Done when a claim about a majority holds for every size, from a proved fact
  that two majorities share a member.
- **Compute with a set known only in part.** A step or a cast that needs the exact answer of `any`
  or `len` over an `aux` set is refused, and with it every claim of the file. In the fuzzer for sets
  and messages that is the most common refusal. Done when a step takes both outcomes.
- **Write a saved fact once for every process.** With a fixed set such as `w[i in 0..2]`,
  `danger prove` saves `!w[0].at(..) || ..` and the same line for `w[1]`. A suggestion already says
  `forall c in 0..2`. Done when a saved fact does too, wherever the general form also proves.
- **Suggest facts about sums, remainders and a process's own number.** When `danger prove` ends in
  `--try 'FACT'`, it is often because the reason is `n % 2 == 0`, `sent - taken <= 4` or
  `turn == i as u8`. Done when following `next:` closes `WINDOW` and `EVENS` in
  `crates/dangerc/src/formal/control/saved/tests.rs`.
- **Prove large models in seconds.** `check --prove` gives up on eleven claims of
  `examples/postgres_fastpath.dg` after 36 CPU-seconds, 41 s at load 40. A recheck with kept answers
  takes 2.7 CPU-seconds for `mpmc_queue.dg` and 1.5 for `gzippy_ring.dg`, most of it in Danger and not
  Z3. Done when finding takes under 10 s and checking under 1 s on an idle machine.
- **Prove a whole package.** `danger prove` takes one file, so CI needs a loop to run `--check` on
  every `.proof` in a project.
- **Prove claims that read state in parallel.** Claims tried by themselves, once all together are too
  much, go four at a time. The attempts before that still take all claims at once and share one
  budget. Done when claims over disjoint state never share an attempt.
- **Check a proof with a second solver.** A proof that a project builds on rests on one z3 build.
  Done when `danger prove --check --solver cvc5` (or a second z3 version) replays a `.proof` file's
  queries, and a claim counts as proved only when both say `unsat`.
- **Record the solver in a `.proof` file.** Two z3 versions give different scopes for the same
  file, and the file does not say which one proved it. Done when a `.proof` file names the z3
  version and `--check` warns when the running one differs.
- **Make claims about another file's functions.** A project that keeps its decisions in one `.dg`
  file and its claims in another has to paste the functions in front of the claims with a script,
  and check by hand that the pasted bodies are the ones that ship. Done when a claims file can
  `use decisions::{f, g};` from another `.dg` file and `check`, `prove` and `.proof` files follow it.
- **Mutate the bodies of named functions.** `danger audit` leaves comparisons alone, so a project
  measures its claims with its own mutation script: each comparison, `&&`/`||`, boolean and integer
  literal of a decision changed once, and every mutant must break a claim. Done when `danger audit
  --mutate f,g` does this, runs the explorer before the prover so most mutants die in seconds,
  takes `// equivalent: SITE REASON` lines, and reports killed, survived and equivalent per site.
- **Destructure tuples in `let`.** `let (a, b): (u64, u64) = ...;` is refused by the prover, which
  leaves a whole model unproved for one helper. Done when tuple patterns lower like two `let`s.
- **Prove a finite deterministic loop.** A single process that walks a literal range, such as a
  truth-table driver `loop { ..; if i == 127 { break; } i = i + 1; }`, is refused as "a loop that
  can repeat without an interleaving point", although the explorer runs it to the end. Done when
  such a loop with literal bounds is unrolled or summarized instead of refused. A pure function
  whose loop bound is a parameter is refused the same way.
- **State a cost budget as one claim.** `budget reads <= c * acked + d;` over ghost counters is
  what a protocol's performance shape needs. Today it has to be split into linear invariants by
  hand, because z3 gives up on the nonlinear amortized lemma. Done when a budget form proves
  amortized bounds over `aux` counters, ideally without the "until the first overflow" scope.
- **Fold `if VARIANT` inside a process for the prover.** The relation folds variant branches only
  in some positions, so a candidate design written as a variant must act through function values.
  Done when any `if variant` in a process body selects one side in the proof.
- **Match every broken claim in `expect`.** `expect [v] => violates a, b;` checks only the first
  failure, so a design comparison needs `danger check` per claim. Done when each named claim's
  verdict is matched.
- **Bounded response.** "retired within k steps of the last release" has no claim form. Done when
  a bounded `leads_to` can be checked and proved.
- **Keep the proved scope when a model has a `constraint`.** A `constraint N <= 1e6;` in the
  `model` block makes `check --prove --json` report every claim at `scope=model`, although
  `danger prove` proves them for every value. Done when the JSON scope is the scope the proof
  reached, and names the constraint only where the proof used it.
- **Seed `--generate` with known facts.** A fresh `danger prove` does not rediscover facts that a
  saved `.proof` has, so regenerating one file's proof fails where replaying it passes. Done when
  `prove` can start from an existing `.proof` or `--try` facts and keep the ones that still hold.
- **Type literals that only meet each other.** `(1 << 40) == 0`, whose literals nothing types,
  is proved, but rustc makes them `i32` and rejects the shift. A step whose need exceeds what the
  compared values show is refused, so the gap is only where the values do not fit `i32` either
  (`formal/control/eval.rs`, `unseen`). Done when such a comparison checks the type rustc infers.
- **Show every unproved claim in a long `prove --json`.** A caller that keeps the tail of the
  output (a 4000-character window) loses most claims' reasons. Done when `prove` prints a short
  one-line-per-claim summary after the JSON, or the JSON leads with the failures.
- **Prove `property` claims.** `danger prove` leaves every `property` (`eventually`, `~>`) to
  the explorer, so a protocol's liveness (SharedMergeTree `part_lifecycle.dg`: `retired`,
  `debts_drain`, `blobs_freed`) holds only at the model's size. Done when one with weak fairness
  proves for every length, as `leads_to` above asks for counts of processes.
- **Prove a file with `refines` or `spec`.** Both are explore-only, and in the same file `panic`
  stays unproved. Done when the refinement is checked by the explorer and the rest still proves.
- **Take several `--try` facts together.** Facts each accepted alone are refused together as
  "given facts could not be checked"; written as `lemma`s they work. Done when `--try A --try B`
  behaves like the two lemmas.
- **Keep linear steps linear beside a product.** With `2 * exc` in context, z3 gave up on
  additive ghost updates that it settles without it, and the outcome changed from run to run
  (SharedMergeTree `shapes/lifecycle.dg`, counters rewritten additively). Done when a step's query
  omits products it does not read, and a fixed seed makes the outcome repeatable.
- **Fold a decision called with constants.** A pure function called with literal arguments inside
  a step is encoded again in every query; computing it once before the loop made the same proof
  several times faster (not measured exactly). Done when such a call folds to its value.
- **Shift by a variable.** `x << k` with `k` a local is refused, though the explorer runs it.
  Done when a shift by a value proved below the width lowers to a bit-vector shift.
- **One clean environment for every CLI test.** `tests/prove.rs` stubbed z3 on PATH, but an
  inherited `DANGER_Z3` outranked the stub, so five tests failed on a machine that set it. Each of
  `cli.rs`, `lifeline.rs`, `prove.rs` and `progress.rs` strips its own list of variables, and
  `claims.rs` looks for z3 on PATH only. Done when one helper runs `danger` with every `DANGER_*`
  and solver variable cleared, and a test opts back in to the real solver by name.
