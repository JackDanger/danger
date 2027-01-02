# The Danger CLI

Run `danger` to see commands for the nearest project. Use `danger help build` for compiler selection, `danger help check` for model options, or `danger doctor` to inspect the tools and directories in use. Help works without Cargo, a network connection, or a project.

## Which command runs?

| Input | `danger build` and `danger run` | `danger check` | `danger test` |
|---|---|---|---|
| Rust package or workspace | `build`: Danger LLVM, which needs the [toolchain](installation.md#verify-the-install), or your rustc with `--backend rustc`. `run`: Cargo and rustc, unless you pass `--backend` | `cargo check` | `cargo test` |
| Standalone `.rs` | rustc | rustc type check | `rustc --test` and the test binary |
| Standalone `.dg` | Generate native Rust and compile it | Local model checker | Compare expectations in coarse and fine modes |
| Rattle program or a directory with `src/main.rt` | Rattle on Linux | Rattle MIR explorer | Use `danger check` |
| Rattle library (`lib.rt` or `--lib`) | Compile without linking. Only programs can run. For a `.dg` file's functions as a C object, see [Functions that C calls](#functions-that-c-calls). | Type-check the library | Use a program to explore schedules |
| Cargo package containing model declarations in `src/*.dg` or subdirectories | Select a [fork backend](backends.md) to compile mixed sources | Check all default models | Compare all model expectations and specifications |

With no path, Danger looks for the nearest `Cargo.toml`, `src/main.rt` or `src/lib.rt`, starting at your working directory. Cargo takes precedence in a directory with both. You can always pass a source file, directory or manifest. A `.dg` extension alone doesn't make a Rust-compatible Cargo source a model.

### Where a fast build stands

`danger fast FILE.dg` (=`danger build --fast`) generates the native Rust and compiles it with rustc; the Rattle dev backend is behind `--backend rattle`, which runs the Rattle daemon on an installed toolchain. A fast build that ran on rustc says so on stderr:

```
danger: fast: the Rattle dev backend is not used (a standalone file's fast build compiles Rust directly; `--backend rattle` takes the Rattle daemon) — used rustc; run danger doctor for setup
```

When no toolchain is installed, the parenthetical names that instead ("no local Rattle toolchain; `danger toolchain install` installs one"). A rebuild with nothing to do says neither. `danger doctor --backend rattle` shows what the toolchain on the machine reaches.

### Start a project

Run `danger new my-app` to create a Cargo application or `danger init --lib` in an existing Rust library directory. Both use Cargo's normal options. Inside any existing Cargo project, run `danger init --model handoff` to add a self-contained `src/handoff.dg` concurrency model that runs locally without Rattle (see [examples/cargo_companion](../examples/cargo_companion)). For Rattle, run `danger new --rattle my-worker` or `danger init --rattle`. These write `src/main.rt` without overwriting a file. From that directory, `danger doctor --probe` checks the toolchain, `danger run` executes it natively on Apple Silicon or x86-64 Linux, and `danger check` explores it. For a remote Linux host, use `danger run --on-host` with a [trusted Linux build host](backends.md#build-from-another-machine). On Apple Silicon macOS or Linux x86-64, install the prebuilt Rattle + LLVM toolchain in one command with `danger toolchain install`.

Create a Rattle library with `danger new --rattle --lib math`. In an existing Rattle project, `danger init --rattle --lib` adds `src/lib.rt`. With both entry points present, the default is `src/main.rt`. Use `--lib` to select `src/lib.rt`.

```sh
danger check math
danger build math --lib --verdict
danger build helpers.rs --lib --backend rattle
```

For one contracted Rust source, `danger check FILE.rs --prove --output OUT.rs`
writes the lowered source and `OUT.rs.pfacts` only after a successful proof.
Both paths must be new. Format 1 lists candidate facts for inspection. It lacks
a derivation tied to each MIR operation. The LLVM emitter refuses nonempty
format 1 files passed to `--proof-facts`, including requests to relax atomics.

On standalone contracted Rust files, `build --release --backend rustc` and `run --release --backend rustc`
can remove a fixed-array bounds check. The contract must prove for all inputs without preconditions.
For an immutable primitive array `a: &[T; N]`, the complete function body must be `a[K]` with
`K < N`, `a[i % K]` or `if i < K { a[i] } else { 0 }` with `0 < K <= N`. The last two take
`i: usize`. An explicit early return works in either direction, including
`if i >= K { return 0; } a[i]`. The pass checks the numeric bounds independently before emitting a slice
`get_unchecked` and retains the guard. It skips files with other item kinds, attributes
(including `forbid(unsafe_code)`), non-ASCII text, string or character literals.
See `literal_index`, `guarded_index`, `early_index` and `remainder_index` in
[ContractElision.antt](../proofs/src/ContractElision.antt).

For a shared integer slice the prover gives each parameter its own symbolic
length and contents. This works even for empty slices. The release pass
also checks that the index and receiver are identical in the guard and
read and that nothing can change either binding between the two.

```rust
#[ensures(|r| i >= a.len() || r == a[i])]
pub fn byte(a: &[u8], i: usize) -> u8 {
    if i >= a.len() { return 0; }
    a[i]
}
```

The equivalent `if i < a.len() { a[i] } else { 0 }` works too. The generated
read is still conditional on `i < a.len()`. The [slice_index theorem](../proofs/src/ContractElision.antt)
covers every length. A weaker guard like `i > a.len()` misses the end index.

The same rustc release path can also replace a guarded `unwrap()` with safe
`unwrap_or`. For example, this function becomes `v.unwrap_or(d)` after the solver
proves its contract for every input.

```rust
#[ensures(|r| v.is_some() || r == d)]
pub fn read(v: Option<u8>, d: u8) -> u8 {
    if v.is_some() { v.unwrap() } else { d }
}
```

The complete body must test the same immutable, by-value argument with `is_some()`
or `is_ok()`, or use `is_none()` or `is_err()` with the branches reversed. The
payload and any `Result` error must be primitive integers up to 64 bits or booleans.
The fallback is a second parameter of the payload type, or, for a single-argument
function, `0`, `true` or `false` of that type. A fallback call could cause side
effects if evaluated eagerly and stays guarded. The file restrictions above apply
and the pass also skips files containing `!`. An early return may replace either
branch, as in `if v.is_err() { return 0; } v.unwrap()`. The remaining expression
must follow immediately, with no reassignment or shadowing.
See `fallthrough_present`, `guarded_unwrap` and
`inverted_guarded_unwrap` in [ContractElision.antt](../proofs/src/ContractElision.antt).

A Rattle library build checks the crate on the configured host. It does not produce an executable or a Rust `.rlib`. A library check has no schedule to explore. Use an executable that calls your library to check schedules. The optional `--verdict` requires matching proof tools and checks the library’s contracts, theorem and MIR typing. It gives no verdict about programs using the library. Standalone Rattle release builds on x86-64 request these proofs by default.

The short commands `b`, `c`, `r` and `t` mean build, check, run and test. You can select a Rust toolchain with `danger +stable build` or `danger +nightly test`. This uses rustup for that invocation only. Common Cargo commands such as `danger fmt --check`, `danger clippy --all-targets` and `danger tree` pass through to Cargo.

Use `danger cargo COMMAND` for an exact Cargo invocation, including project-specific aliases and plugins. For example, `danger cargo build --help` prints the complete option list from your installed Cargo. `danger build --help` covers Danger's inputs and backend options.

### Rust projects

Cargo commands keep your flags, environment, diagnostics and exit status. A bare `danger check` also explains the scope on standard error. Use `--cargo` or the usual Cargo flags for unmodified Cargo output. In `danger run serve --help` both `serve` and `--help` go to your program. Use `--` when the first argument is a flag, source filename or project path, for example `danger run -- input.rs`. Tests use `--` to separate harness options.

```sh
danger build --release --locked --workspace
danger build --manifest-path tools/Cargo.toml --bin worker
danger check --all-targets --message-format=json
danger test -p worker queue::tests -- --nocapture
danger run --bin worker -- --help
```

In a mixed package, use `danger check --cargo` or `danger test --cargo` to select Cargo explicitly. Cargo-only flags such as `--workspace` and `--locked`, and Rust test filters, also select Cargo. For a workspace member, `-p NAME` discovers models in the selected package. Use `-p NAME --module MODULE` to choose one. Multiple package selections and workspace-wide checks go to Cargo. With an explicit model option, Danger reports incompatible flags.

For alternate Cargo builds and MIR checks, `--locked` requires an up-to-date lockfile, `--offline` keeps Cargo offline and `--frozen` combines them. Select features with `-F`, `--no-default-features` or `--all-features`. For example, `danger build --backend rattle --locked --all-features` uses Cargo’s source cache and stages the crates the compiler needs. A configured remote backend still connects to its build host.

```sh
danger check lib.rs --edition 2024
danger build --lib helpers.rs -o libhelpers.rlib
danger run hello.rs -- 'two words'
danger build hello.rs --release -o bin/hello
danger test hello.rs -- --list
```

Single `.rs` files default to Rust 2021. `danger check lib.rs` checks a library automatically. `danger build lib.rs` writes an `.rlib` and prints its path. Add `--lib` to check or build a library with another filename using rustc. Use `--edition 2024` for Rust 2024 with rustc, a Rattle backend or the MIR explorer. Cargo reads each crate’s edition from its manifest. For a crate with dependencies, pass the package directory so Cargo resolves the dependency graph. Select a backend explicitly with `danger build --backend NAME` or `danger run --backend NAME`. See [backend setup](backends.md) before sending sources to a build host.

## Check a model

```sh
danger example
danger example counter -o counter.dg
danger test counter.dg --list
danger test counter.dg
danger check counter.dg --variant racy
```

`danger example` refuses to overwrite a file. `danger demo --source` prints the same counter. Its `model` block sets two increments per worker for exploration. The native program uses the full `ROUNDS` parameter.

- `check` runs one case. Repeat `--variant NAME` to combine variants. Use `--fine` for smaller steps, `--model NAME` for a named parameter set, or `--spec NAME` to explore an abstract specification by itself. With `--spec NAME`, each `refines TARGET from NAME` is checked as well. `--trace FILE` replays one recorded schedule instead of exploring; see [the formal report](formal-analysis.md#replaying-an-observed-trace).
- The local checker answers for a small model by interpreting it while `rustc` checks its types and borrows, without generating code. A model that the interpreter does not know in full or that takes it longer than 0.1 s is compiled. Both give the same verdict, state count and traces. `DANGER_CHECKER=compiled` always compiles. An operation on constants that must overflow, in code that no run of the model reaches, is refused only once the model or the program is compiled.
- `test` reads the file’s `expect` lines. An expected violation matches only if the checker finds the specified failure. The local checker tests both step sizes and checks each eligible specification separately. MIR tests use one mode per run. Set `--fine` to select that mode.
- If the explorers model a wait differently, [`#[expect_local(VERDICT)]`](syntax.md#expectations-and-danger-test) on an `expect` line selects the exact verdict for both local modes. MIR uses the verdict after `=>`. Preview either plan with `danger test --list --explorer local` or `danger test --list --explorer mir`.
- `danger audit FILE`, or `danger audit PACKAGE` for each model of a Cargo package, breaks the program on purpose and reports each break that [no claim notices](audit.md), with a line to add. When every case of a single file matches, `test` runs a quick version and names the first gaps. In JSON the answer is `audit`. It does not change the exit code.
- `--quick` skips slow expectations. The local checker defers [experimental unwind cases](unwinding.md). A skipped or deferred case has no verdict. With the in-tree Rattle compiler, use `danger test examples/unwind_linear.dg --explorer mir` to run them. Add `--fine` for the second scheduling mode.
- Both explorers run without a state count limit by default. Use `--max-states N` to give each search a budget of N distinct states. Revisits cost no slots. Discovering another state after the budget runs out gives `INCOMPLETE`. Older MIR toolchains may impose their own default. A large search can exhaust memory, and an infinite search may never finish; the MIR explorer then says `still running (Ns)` on stderr every 10 s (see [driving it](explorer.md#driving-the-explorer-from-danger)).
- `-D NAME=VALUE` (or `-DNAME=VALUE`, repeatable) sets `param NAME`, or the model value of `shape NAME`, for this run of any command: `check`, `test`, `prove`, `audit`, `emit`. It wins over the file's value and over every `model { .. }` block, and reaches imported params too. A name that is no param or shape of the file is refused.
- `--no-liveness` omits liveness checks. Only use it when that narrower question is intentional.
- `--no-symmetry` makes the local checker explore every relabeling of [interchangeable processes](explorer.md#interchangeable-processes). The verdict is the same.
- `--every-failure` makes the local checker go on past the first broken claim. Without it the search [stops some time later](claims.md#after-a-failure), and a claim it has not broken by then is `unchecked`. With it the search goes to `--max-states` or its end, each claim that breaks gets its trace, and a claim that never breaks in a finished search holds.

For large local searches, Danger keeps the visited states in RAM as long
as a quarter of the machine, or 1 GiB, would stay free. A table that grows by
at most a sixteenth of what is free past 1 GiB may always grow. Danger asks
again each time, and a limit on the process's control group counts too.
After that it writes older discovery records to a private temporary file.
To use a specific volume, set `DANGER_STATE_DIR` to an existing directory
on it. `DANGER_STATE_MEMORY_MB` sets a fixed approximate budget for the
visited index and snapshot cache in MiB instead, and the tree of states that
the checker's threads share takes at most half of it. On Windows, where Danger
does not read the free memory, the budget is 256. Liveness graphs, the model,
replay paths and compiler memory are additional. `DANGER_STATE_DISK_MB`
caps what the search spills, in MiB. Set it to 0 to forbid spilling. Without
it, the cap is an eighth of the disk free in `DANGER_STATE_DIR` when the
search first spills, so two searches on one machine cannot fill its disk
between them. The N shards of `--shards N` spill to one disk, so they share
one cap, each taking an Nth of it. Reaching the cap gives `INCOMPLETE, the
search spilled its cap on disk`: set a larger cap, or split the search over
machines with `--shard K/M`, each with its own disk. The
progress line every million states names the MiB spilled and the cap. The
checker also checks for 4 GiB of free space before each batch. If storage
is unavailable it returns `INCOMPLETE`. See [state storage](explorer.md#local-state-storage).

A search that has to read older states back from disk can become slow. The
checker measures that. Once those reads have taken over a minute and more
than half of the time so far, it stops with `INCOMPLETE` and a nonzero
exit. `--allow-slow-storage` makes it go on.

### Prove a model

`danger prove FILE.dg` proves every invariant, lemma and transition by induction, and each `property` that it can, and saves the facts it needs in `FILE.proof`. `--try 'FACT'` tests a suggestion, `--check` asks only whether the saved proof is current, `--fresh` starts over and `--json` prints one object, whose `outcome` matches its `status`. It exits 0 when every invariant, lemma and transition is settled, 1 when a real run breaks one, 2 when a claim or fact is not proved or a proof rests on something open such as `overflow`, 3 on a refusal and 4 on invalid input. With `--check` it exits 0 when the file is current, even if a claim stays open. A `property` that it cannot prove is listed as not settled and changes the code only if it has a bound or nothing else is declared. It says nothing of a `refines` or a hot `monitor`, and of `deadlock` and the other built-in claims only what the proofs need: `not_checked` names those left, and `next` is the command that decides them. See [saved facts](formal-induction.md#saved-facts).

`danger prove FOLDER` does this for every model of a package or a folder, and `danger prove FOLDER --check` for every saved proof in it, for each variant and spec that has one. Run the second in CI. It exits with the code that needs attention first, and a `.proof` file whose model is gone counts as out of date. `--json` lists the reports as `models`.

A proof gives up after 15 minutes of wall-clock time and reports the claim undecided. The work limit, not the clock, decides every verdict, so on a slow or busy machine `DANGER_PROVE_GUARD=SECONDS` lets the same proof finish.

A proof still at work says so on stderr every 30 seconds. `--timeout SECS` (or `DANGER_PROVE_TIMEOUT=SECS`) ends it then with a verdict: `UNDECIDED: danger prove ran out of its SECS s (--timeout) with N still open: CLAIMS`, or with `--json` an object whose `verdict` is `timeout` and whose `open` lists each claim, and exit code 2. Prove one claim at a time with `--only CLAIM` to find the one that takes the time.

The solver is built into `danger`, and no other program is run. Messages call it `z3`, and [what that means for trust](formal-induction.md#what-a-proof-rests-on) is in the guide. Its answers are kept beside the builds, for this `danger` and the exact question, so a proof after an edit asks only what the edit changed. Attempts that spent all of their work are kept too and not repeated. `DANGER_PROVE_ANSWERS=off` asks everything again. `DANGER_PROVE_ANSWERS=verify` also fails if an answer or such an attempt ends differently from the kept one. When `danger prove` exits 0 and changed no file, the same command prints the same answer at once until the program, the `.proof` file, the options or `danger` changes. `--fresh` or any `DANGER_PROVE_` setting searches for the proof again, and still uses kept answers unless `DANGER_PROVE_ANSWERS` says otherwise. Several target directories can share what is kept with `DANGER_SHARED_DIR=DIR`. They then share compiled checkers too, up to 1 GiB, so a new worktree does not compile again what another has.

### Shape lint

A model runs at a small shape, such as 3 replicas and 8 names, and production runs at a large one. A
bound that was written as the model's size passes every check and fails in production. `danger lint
FILE.dg` finds such bounds. It needs the shape: write `shape NR: u64 = 3 prod 64;`, which is
`const NR: u64 = 3;` with the production size beside it, or pass `--prod SHAPE.dg`, a file of the same
constants with their production values (a constant that follows from them, such as `4 + 3 * SL`, is
worked out at both sizes). In every function that a model does not run, it reports:

| Rule | Finds |
|---|---|
| `literal-bound` | a range's end, the count of a range, or a comparison (`<`, `<=`, `>`, `>=`, the literal on either side) with a literal, or a constant that is no shape, equal to a shape's size or that size minus one |
| `literal-cap` | a counter or the index of a loop over a shape that grows, capped (`< 5`, `<= 4`, `>= 5`, `5 > k`, `== 5`) or wrapped (`& 3`, `% 4`) below the production size |
| `sentinel` | a bound that starts at `u64::MAX` or `!0`, is lowered only under a condition and then bounds a comparison: where no read succeeds, it admits everything |

It exits 1 on any finding, 0 on none, and `--json` prints `shapes` and `findings`. Sizes of 64 and
more are not matched, since such a literal is more often a word's width. It cannot see what a value
means: that a failed status is read as absence, or that two shapes are equal only by chance. The six
bugs in `crates/dangerc/tests/fixtures/shape/bugs.dg` show what it finds and what it does not.

### Coverage matrix

A claim that holds says nothing of the steps no run took. `cover NAME: EXPR;` names a state that a
run should reach, and `cover run[p in 1..23]: EXPR;` one goal `run[p]` for each `p`. `danger check`
asks each goal of every state it reaches, which adds no state, and prints `COVERED: run[3]` or
`UNCOVERED: run[3]`, and `covered` and `uncovered` in its JSON. One state is enough: a check that
stopped early, or broke a claim, still shows what it reached, and an `UNCOVERED` goal of a search
that did not finish may yet be reached.

A `coverage` says which goals each kind of model must reach:

```
coverage faults for p in 1..23 {
    column "0 faults": run[p] when FAULTS == 0;
    column "1 fault": flt[p] when FAULTS >= 1;
    names "insert", "cover (merge)", "sync";
    optional p in [9, 10] because "not in the first release";
    optional "0 faults" p in [7, 8] because "only after a session loss";
}
```

`danger coverage FILE.dg --jobs JOBS [--results DIR]` checks each job, a line `MODEL` or `FILE MODEL`,
and `--results DIR` alone reads the `danger check --json` answers kept in `DIR`. A cell holds each
model whose `model` values make the column's `when` true and whose check reached the cell's goal. It
prints the matrix as Markdown, or one object with `--json`, and exits 1 when a cell that is not
`optional` is empty or a job gave no answer. `--spec`, `--variant` and the options after `--` go to
each check.

### Downstream

`danger downstream DIR --gates CMD --pinned BIN` tries this Danger on a downstream project before a
push: it runs the project's gate command in `DIR` twice, with `BIN`, its pinned Danger, and with this
one (`--local BIN` names another). Each side puts a `danger` of its own first on `PATH`, also named in
`DANGER`, which runs that side's binary with the same input and output and notes each run's directory,
arguments, exit code and `outcome`. So the gate command needs no change. Runs are matched by directory
and arguments, and so is the gate command's own exit code. It lists each verdict that changed as
`WORSE` (it passed with the pinned Danger and not with this one), `BETTER` or `CHANGED`, and exits 1
when one is `WORSE`. With `--json` the answer is one object (`changed[]` with `run`, `move`, `pinned`,
`local`), and the gates' own output goes to stderr.

```sh
cargo build --release -p dangerc
target/release/danger downstream ../engine --gates 'python3 tools/gates.py' --pinned ~/pin/danger
```

### Requirements

`covers "ID"` after a claim's name links it to a requirement: `invariant own_view covers "R-C6": ..;`,
`property settles covers "R-A9" for r in 0..2: ..;`, `ensures own_sync covers "R-C16" on return { .. }`.
A claim may cover several, `covers "R-C14", "R-C16"`.

`danger coverage --requirements REQUIREMENTS.md FILE.dg..` reads the ids of a Markdown file: the
first cell of each table row, the first word of a heading and of a list item, where it is one word
that starts with a letter and holds a digit (`R-C3`, `P3`). It runs `danger test FILE --json` for each
file and lists each requirement with the claims that cover it, the best verdict of a run with no
variant (`proved for every size`, `proved at the model's values`, `checked at the model's sizes`,
`accepted`, or what else it was), and each variant whose `expect` matched with the claim broken.
It exits 1 when a requirement has no claim, when no claim that covers it has such a variant, or
when a claim covers an id that the file does not have. `--results DIR` keeps each answer as
`DIR/STEM.test.json` and reads it again unless `--fresh`. `--json` prints one object with
`uncovered`, `untested`, `unknown`, `problems` and a `rows` entry for each requirement. The options
after `--` go to each `danger test`.

### Linearization points

A linearizable mapping checks a concrete implementation against a sequential
specification. Each process instance represents one operation. Choose the
edge where its effect first becomes visible.

- `canonicalize FN;` inside a `spec` names a pure canonicalizer applied when
  comparing states (and kept apart from the actions so read/write analysis stays
  clear; the older `normal FN;` spelling still works with a deprecation warning).
  The checker enables stubborn-set partial order reduction on specs
  automatically when actions are independent; pass `-- --no-por` to disable it.
- `fault` declarations inside a `spec` build reusable adversary queues:
  `fault late NAME(elem: Type, capacity N) [budget B] [droppable] { .. }`
  (canonical sorted queue with `NAME.defer(val)`, `NAME.can_defer()`, `NAME.pending`,
  `NAME.faults`, generated `apply_NAME` and optional `drop_NAME`),
  `fault session NAME [budget B] { .. }` (`NAME_session_lost`), and
  `fault partial_delete NAME(elem: Type, capacity N) [budget B] { .. }`
  (per-element `partial_NAME` from sorted batches). Older flat helpers
  (`defer_NAME`, `can_defer_NAME`, `NAME_pending`, `NAME_faults`) still work with
  deprecation warnings. See [fault_queue.dg](../examples/fault_queue.dg).
- `network` declarations inside a `spec` (deprecating `mailbox` inside `spec`)
  generate canonical sorted packet queues and network discipline actions:
  `network NAME(msg: Type, peers N, capacity C) [rounds R] [partial_sync DELTA] [lossy_before_gst] [authenticated] [byzantine F [forge in DOMAIN]] { .. }`.
  Use `NAME.send(..)`, `NAME.can_send()`, `NAME.has_pending()`, `NAME.max_age()`,
  `NAME.is_faulty(id)`, `NAME.faulty_count()`, `NAME.pending`, `NAME.stable`,
  `NAME.faulty`, and `NAME.dropped` across actions and claims (older `verb_NAME`
  and `NAME_field` spellings still work with deprecation warnings);
  generated actions (`NAME_gst`, `NAME_tick`, `NAME_drop`, `NAME_corrupt`,
  `NAME_forge`, `NAME_deliver`) share the same traces in `danger sim --spec` and
  `danger check --spec --trace`. See
  [network_rounds.dg](../examples/network_rounds.dg).
- `#[linearizable(worker => increment)]` requires `worker` to perform the
  enabled `increment()` action at completion: the step in which its code
  returns. Under `--fine` a lock is released by a later step of its own, so
  a call whose effect is its last locked block linearizes in that block's
  step, and the release that follows must leave the mapped state unchanged.
  In
  [the counter](../examples/linear_counter.dg), a skipped increment
  stutters and a double increment matches another action. Plain refinement
  permits both, but the specified operation rejects them.
- `#[linearizable(producer @ published => enqueue(i))]` selects the edge
  **entering** `label published;`. Put the label immediately after the
  operation, before any bookkeeping. The process's declared index `i` must
  equal the sole `usize` parameter of the abstract action. The index includes
  the process range's lower bound. The action must admit this argument in
  its domain and enable it in the current abstract state.
- A label and an argument are independently optional. List operations
  separated by commas. All other edges must leave the mapped state unchanged.
  The checker counts visits per process instance. A second entry fails
  immediately. Completion without an entry fails even for an action that
  leaves the abstract state unchanged.

[The two-slot FIFO](../examples/linear_queue.dg) has two producers and two
consumers. Producer IDs are the payloads. A consumer writes the value it
removed into its own result slot. The mapping exposes both the queue and
the two results, so the spec can distinguish returning the wrong item
from correctly advancing the head. Calls can overlap after releasing the
mutex and before updating the completion count.

```dg
#[linearizable(producer @ published => enqueue(i), consumer @ removed => dequeue(j))]
refines Fifo { first: queue[0], second: queue[1], result: [queue[2], queue[3]] }
```

```sh
danger test examples/linear_queue.dg
danger check examples/linear_queue.dg --variant wrong_item
danger check examples/linear_queue.dg --variant wrong_result
danger check examples/linear_queue.dg --spec Fifo
```

The last command checks the sequential model by itself.
[Linearization.antt](../proofs/src/Linearization.antt) shows that erasing
internal stutters preserves the order of marked operations and the endpoints.
Its `visit_counter` theorem proves that saturating the visit count at two
preserves the test for exactly one entry. For a process that runs a loop of
calls, prefix each point with `each` and list multiple points per process
separated by commas. Pass any combination of process indices and local
variables as action arguments, and bind the operation's return value with
`-> resp` (matching the action's trailing parameter) or `-> resp from var`
(matching the spec variable `var` after the action). See
[repeated calls](../examples/linear_repeated.dg). The local checker checks
safety at the model's sizes; pending calls can remain pending. Arbitrary
argument expressions remain outside this check.

### Deterministic simulation

By default, `danger sim FILE.dg` takes one seeded walk through the local checker's
compiled model. It samples the schedule and the same choices that `check` explores, including
loss and duplication on mailboxes that allow them. Use the same model, Danger
version, options and seed to repeat the original walk. Seed 0 and 1,000 steps are
the defaults. Rust code called by a model must be deterministic.

```sh
danger sim examples/alternating_bit.dg --seed 7 --steps 200 --variant ignore_bit --write-trace run.json
danger check examples/alternating_bit.dg --variant ignore_bit --trace run.json
```

Use `--seed START --seeds COUNT` to search consecutive seeds in a single
checker invocation. Each walk begins at the initial state with a fresh
`--steps` budget. The search stops at the first sampled safety failure
and prints its seed. The range must fit in an unsigned 64-bit integer.
For example, the faulty redo log can lose power between two repair steps.
Find a failing seed, rerun it alone, then replay the reduced trace.

```sh
danger sim examples/redo_log.dg --spec Ledger --variant add_twice --seeds 32 --steps 24 --write-trace redo.json
danger sim examples/redo_log.dg --spec Ledger --variant add_twice --seed 20 --steps 24
danger check examples/redo_log.dg --spec Ledger --variant add_twice --trace redo.json
```

For this version of the example the first failing seed is 20. The
[`repeat_seed` theorem](../proofs/src/LocalOracle.antt) shows that selecting
the first failure from a sequence preserves its seed and trace, assuming a
deterministic walk and reduction for each seed.

If a model declares a process or spec action named `crash`, `--fault 5:crash`
reserves it for the fifth step. Repeat the option to request further steps of
the same or other fault processes. An injection runs one normal model step.
Its guards still apply. The walk stops if the requested step is blocked or no
sampled process can move. A blocked sample leaves other choices unexplored.

To pin a choice inside an injection, append `=INDEX` or a comma-separated
list of indices to the fault. Copy the zero-based indices from the printed
step or its trace. These select branches in the current state. They need
not equal the values returned by `choose`. In a spec, one index selects
an enabled tuple of arguments when there are several successors. A step
with no choice takes no indices. Missing, extra or out-of-range indices
in a supplied list give an input error. Omit the list to sample the step.

```sh
danger sim examples/byzantine_multicast.dg --spec Multicast --variant trust_one \
  --steps 2 --fault 1:corrupt=1 --fault 2:byzantine=0
```

[Storage specifications](formal-analysis.md#storage-specifications) generate
`crash`, `recovery` and independent persistence actions. Use `--fault 3:crash`
to inject a power failure or `--fault 2:persist_commit` to persist just
the word named `commit` at the second step.

A panic, failed invariant, transition or refinement exits 1. The simulator
tries deleting chunks of the schedule, keeping a deletion only when the
remaining recorded choices reproduce the same failure from the initial state.
It spends at most 100,000 replay steps on shrinking. Other sampled runs exit
2, even at normal termination. Check deadlock, leaks, weak-memory robustness
and liveness separately with `danger check`.

`--write-trace FILE` creates a new JSON file with the reduced schedule on
failure or the last sampled schedule otherwise. The description records
the selected seed. Each step names its process or action. Replay with the original `--fine`,
`--model`, `--spec` and `--variant` settings. Each recorded `choices` array
gives zero-based indices at the choice points within that step. Replay
rejects indices outside the current domain and missing or extra digits.
Omit the entire field for an observation that does not specify choices.

### Partial synchrony and Byzantine voters

Two bounded specs share [network guards](../examples/network/adversary.rs).
Save a standalone copy with `danger example gst_link -o link.dg` or
`danger example byzantine_multicast -o votes.dg`. The command includes
the guard code in the saved file.
To use the guards in another model, copy the module under the model's directory
and include it with `#[path = "network/adversary.rs"] mod network;`. Put
`network::may_tick(stable, pending, age, bound)` on the clock action. Set
`stable` once in a weakly fair `gst` action. The scheduler can postpone global
stabilization (GST) for any finite number of actions. After GST the clock
cannot advance past the deadline while honest messages are pending. Delivery
must still drain those messages. The examples give delivery weak fairness.
Time here counts model ticks, so an arbitrary number of actions may occur
between two ticks.

[Link](../examples/gst_link.dg) allows loss and retransmission of one request
before GST. Its two-tick deadline starts at the later of GST and enqueue.
The `late` variant permits an extra tick, and `no_retry` breaks eventual
delivery when a packet is lost. Two coverage goals check that early loss and
successful retry are reachable.

[Multicast](../examples/byzantine_multicast.dg) sends one proposal from four
authenticated voters to two recipients. A bit per sender records the first
vote at each recipient. Honest voters send YES. An adversary can compromise
any one voter, even after it has sent a vote. It can withhold a vote, vote NO
or send conflicting votes to different recipients. The compromise budget
counts identities across the whole run. With one fault, both recipients
eventually get three YES votes. Trusting one NO permits false rejection.
Two silent faults can prevent a quorum. The [AnTT bound](../proofs/src/Byzantine.antt)
shows that the number of negative votes cannot exceed the fault budget given
one authenticated slot per identity and no honest NO votes. The model assumes
authentication. The theorem covers vote counting, leaving timing and progress
to the finite explorer.

```sh
danger test examples/gst_link.dg
danger test examples/byzantine_multicast.dg
danger sim examples/byzantine_multicast.dg --spec Multicast --variant trust_one \
  --seed 2 --fault 1:corrupt --fault 2:byzantine --write-trace false-rejection.json
danger check examples/byzantine_multicast.dg --spec Multicast --variant trust_one --trace false-rejection.json
```

The last two commands reproduce a safety violation. Use `danger check` for
the liveness claims. These examples use explicit spec actions. They leave
native transports, unbounded queues, and multi-round consensus outside the model.

### Trace replay

`danger replay FILE.dg --trace TRACE.jsonl [--spec S] [--project FN] [--variant V].. [--json]`
checks a trace that an adapter recorded from the real system against the program. Each
line is one JSON object. `{"call": "ex_multi", "args": [W, OUT, 3], "result": [..]}` runs a function
of the program on the arguments and compares what it returns. `{"action": "put", "args": [2],
"before": {..}, "after": {..}}` takes a step of the spec: it sets the variables `before` names (the
others keep their values from the steps before, from the spec's first state), checks that each
argument is in the action's domain and that its guard holds, runs it, and compares the variables
`after` names. An object compares only the fields it names, and a number may be a `"0x.."` string.
An action line may also carry `"schedule": {"depth": "rounds", "work": 16, "ops": [{"id": "a", "cost": 1, "after": []}]}`
to check an observed acyclic dependency DAG against numeric or spec-variable depth/work budgets
and report the critical path and any violated invariant.
The concrete-to-model mapping can live in the `.dg` file as
`project S(raw: ConcreteSnap) { var: expr, .. }` (which handles both `"before"`/`"after"` and
explicit `"concrete_before"`/`"concrete_after"`, as well as `"concrete_after"` in `--history`), or
be overridden on the command line with `--project FN` (the older `abstract` / `--abstract` spellings
still work with a deprecation warning).
A value is JSON by its type: an integer, a bool, a `String` or `char` as a string, a `Vec`, array or
tuple as an array, an `Option` as the value or `null`, a `Result` as `{"Ok": ..}` or `{"Err": ..}`,
and the program's own structs and enums without generics (including spec variables and action
parameters) as a struct's object of its fields (an
array for a tuple struct) and an enum's variant by name (`"Wide"`) or as an object of its name and
what it holds (`{"Packed": 3}`, `{"Ranged": {"lo": 1, "hi": 2}}`). A parameter may borrow: `&str`,
`&[T]` and `&T` are read as `String`, `Vec<T>` and `T` (`fixtures/replay/codec.dg`). A function that
takes `&mut`, `self` or a generic cannot be called from a trace.
It exits 0 when every step agrees; 1 at the first that differs, with the line, the step and the first
word that differs (`DIVERGED: line 4: action ack: after.ver: trace 1, model 2`), a guard that is
false, an argument outside its domain, or a panic of the model; and 4 for a line it cannot read.
The functions are compiled natively with `rustc`, as `danger emit --functions` writes them, with
overflow checks, and with every variant false unless `--variant` names it
(`crates/dangerc/tests/replay.rs`).

Several `--trace` files, or a directory of `trace.S.P.jsonl` files, are merged into one order with
`--order KEY,..`: lines are sorted by those keys, and a line without them keeps the keys of the line
before it in its file. A line with a `"trace"` key is a header and is skipped; a torn last line is
ignored; after a line `{"dropped": N}` the steps are unchecked until the next line with a `before`.
The last line of the output is `VERDICT PASS checked=N unchecked=M`, or `VERDICT FAIL first=FILE:N
step=K`. The JSON report has `traces` and
`verdict`.

### History replay: linearizability

`danger replay FILE.dg --spec S --history H [--unbounded NAME,..] [--by KEY] [--budget N]
[--core-tries N] [--json]` asks whether a concurrent history of the real system is linearizable
with respect to `spec S`: whether some order of its ops, consistent with their times, is a run of
S's actions that gives every result the history saw. `H` is one JSON object a line, or one document
whose `ops` is an array of them (a line or a document with a `history` or `format` key is a header).
An op:

| Field | Means |
|---|---|
| `effect` or `action` | An effect bound to S, whose `result` is compared with what the action allows; or an action of S. `action` names an effect when S has one of that name. |
| `args` | An array, or an object by parameter name. A parameter it does not name is read from the op's own field of that name (`stmt`), then from its `result` object (`ids`); `mod_` reads `mod`. An action's parameter that none names and that has a domain is any value of the domain. |
| `invoke`, `complete` | Integers, in any one unit; a float is rounded. Op A precedes op B when A completes before B is invoked. |
| `outcome` | `ok`: it took effect within its interval. `info`: it may have taken effect at any time after its invoke, or never, and its result is not compared. `fail`: it did not, and is skipped. Without an `outcome`, a `complete` of `null` or `"pending": true` is `info`. |
| `after` | For an action: the variables of S after it, compared as in a trace. |
| `follows` | Ids of ops it comes after, whatever the times say. |
| `id` | Its name in the report, and in `follows`. |

A spec action's parameter may have no domain (`action select(r: u64 in 0..3u64, ids: Vec<u64>)`): it
is given only by an effect or a history, and `danger check` never takes the action with it.
`--unbounded NAME` lets the ops of that name take effect after they returned (an asynchronous
mutation). `--by KEY` checks the ops with each value of their field `KEY` apart, which is sound only
when S is a product of independent parts by that key.

The search is Wing and Gong's with Lowe's memo: it remembers each set of linearized ops with the
spec state it led to. With a bounded number of ops in flight it handles 10^4 ops in about a second
(`ten_thousand_ops_with_eight_in_flight_are_searched_and_a_lost_write_among_them_is_found` in
`crates/dangerc/tests/replay.rs`). It exits 0 with `LINEARIZABLE`; 1 with `UNLINEARIZABLE`, the
shortest prefix by completion time that has no order (the op whose completion no order gets past),
and its core; 2 with `UNDECIDED` when it sees `--budget` states (2,000,000 by default) first; and 4
for an op it cannot read. The core is found a little before that op: every state that the ops before
a cut can leave is collected, and each completed op after it, the latest first, may be left out
while there is still no order. What stays has no order from any of those states even when every
other op after the cut may not have happened. The report lists the core, the ops in flight at the
cut and the states before it; `--json` gives the core's ops as `core`. Fixtures:
`fixtures/replay/register.dg`, `register_ok.jsonl` and the planted `register_lost.jsonl`, and the
documents `register_doc_ok.json` and `register_doc_lost.json`.

### Functions that C calls

`danger emit FILE.dg --functions --tests cpp|rust` writes a test of each exported function. A parameter
is a `bool`, a fieldless enum, an unsigned integer, or an array of unsigned integers or `bool`s (by
value, as `fn step(st: [u64; SW], input: [u64; IW]) -> [u64; OW]`), and so is the result. Each input is
a row, with the function's value worked out by Danger's interpreter from the `.dg` file, not by the
object under test. An input that breaks the `#[requires]`, or at which the function panics, is left out.

- **Every input**, where the parameters are scalars and at most 4096 inputs are left once a
  `#[requires]` bounds the integers (`x < K` or `x <= K`, `K` any constant).
- **Its paths**, otherwise. The solver reads the function's own decisions (each `if`, `match` arm and
  `bool` it returns) and finds an input for each side of each, then for each edge of each comparison
  they make (`a == b`, `a == b + 1`, `a + 1 == b`), then for the paths left, at most 64 inputs in all.
  The comment above each test says how many paths it found (`all N` when there are no more), how many
  sides of its decisions and edges of its comparisons the inputs take, and which sides no input
  reaches. The last line sums them over the file. An array result is compared word by word, and a
  failure names the row and the word.

The C++ file declares the exports by their symbols (`--prefix` as for the build), and
`danger_decision_tests()` prints each input where the object differs and returns how many; its `main`
runs it unless `DANGER_DECISION_TESTS_NO_MAIN` is defined. The Rust file is a `#[cfg(test)]` module to
append to `danger emit --functions` for `rustc --test`. A function it leaves out is listed at the end with why.
`--check FILE` says whether a committed test is still current.

```sh
danger build steps.dg --functions -o libsteps.a
danger emit steps.dg --functions --tests cpp > steps_test.cpp
c++ -std=c++17 steps_test.cpp -L. -lsteps -o steps_test && ./steps_test
```

`danger build FILE.dg --functions [-o libSTEM.a | STEM.o]` compiles the file's functions, the ones
`danger emit --functions` writes limited to what the exports reach, into a freestanding relocatable
object with a C ABI, and writes
`OUT.h`, a C99/C++ header for it, and `OUT.exports` beside the output. The host needs no Rust: it
links the object with `cc`. `-o x.o` or `--emit obj` writes the object; otherwise (`--emit staticlib`)
an archive of that one object. Without `-o` the output goes under `target/danger-build/cabi/`, and the
path is printed.

```sh
danger build steps.dg --functions -o libsteps.a        # libsteps.a, libsteps.a.h, libsteps.a.exports
cc host.c libsteps.a -o host
danger build steps.dg --functions --target x86_64 --emit obj -o steps-x86.o
```

Each `pub fn` whose parameters and result have a C form is exported as `PREFIX` + its name, where
`PREFIX` is the file's stem and `_` unless `--prefix P` says otherwise. `--export f,g` exports only
those (and fails, naming the reason, for one with no C form); `--export f=SYMBOL` exports `f` as
`SYMBOL`. A `pub fn` left out is listed with its reason at the end of the header. The C forms:

| Danger | C |
|---|---|
| `u8`..`u64`, `i8`..`i64`, `usize`, `isize`, `f32`, `f64`, `bool` | `uint8_t`..`int64_t`, `uintptr_t`, `intptr_t`, `float`, `double`, `bool` |
| a fieldless `enum E` | `PREFIX_E`, a `uint32_t`, and `#define PREFIX_E_V` for each variant |
| a `struct S` with named fields of these types | `PREFIX_S`, a C struct of the same fields in order |
| `[T; N]` parameter | `const T name[N]`, a pointer to N items |
| `[T; N]` result | a last parameter `T out[N]` (`out_` if a parameter is `out`), and the function returns `void` |
| `&[T]` parameter of scalars | `const T* name`, and a `size_t name_len` |
| `&mut [T]` parameter of scalars | `T* name`, and a `size_t name_len`; the function's writes reach the caller's items |
| `&[T; N]` / `&mut [T; N]` parameter of scalars | `T name[N]` (`const` unless `mut`); the wrapper hands the caller's items over, and a `&mut`'s writes reach them |

Tuples, raw pointers (`*const T`), references to scalars (`&T`, `&mut T`), `Option`, generics,
`String` and `Vec` have no C form. A slice's items must be scalars, whose C layout is their own, so
the wrapper hands the pointer over with no copy. The header also
defines every integer and `bool` `param`, `variant` and `pub const` as `#define PREFIX_NAME` (with
the build's `--variant`s), so `PREFIX_SW` sizes the host's arrays. The build compiles only what the
exports reach (`crate::gen::reach`), since the freestanding crate has no allocator and an
unreachable sibling that uses one would refuse it. Every number in the header comes
from the compiled object (a `.danger.cabi` section of `u64`s that rustc computed), and each struct's
size, alignment and field offsets are `_Static_assert`s (`static_assert` in C++), so a compiler that
lays a struct out differently fails to compile the header.

The object is sealed as a `--lib` archive is: its only global symbols are the exports. It has no
`_start`, no runtime to start and no allocator, and its only undefined symbols may be `memcpy`,
`memmove`, `memset`, `memcmp` and `bcmp`; the build fails if it would need anything else (a function
that uses `Vec` or `String` is refused by rustc first). A function that reads no `static` of the file
is reentrant and safe to call from any thread. Every pointer must be valid and aligned for its array.

A panic inside a function (an index out of bounds, an overflow while overflow checks are on, which is
the default and off with `--release`, a division by zero, an `assert!`) and an enum argument that names
no variant run a trap instruction, as `__builtin_trap()` does (`brk #0x3e8` on aarch64, which Linux
reports as `SIGTRAP`; `ud2` on x86-64, `SIGILL`). Nothing unwinds into the caller and no libc is
called. `--panic refuse` makes a panic a build error instead: the build fails unless every panic is
optimized away, which a link that keeps only what the exports reach (`ld -shared --gc-sections`)
tells.

`--target aarch64` or `x86_64` picks the architecture; the default is this machine's. The object is
for Linux (ELF), and uses no libc, so glibc and musl hosts alike link it. On aarch64 the object
carries the `GNU_PROPERTY_AARCH64_FEATURE_1_BTI` and `_PAC` notes: it and the `core` it links are
compiled with `-Zbranch-protection=bti,pac-ret`, with a nightly rustc as for `--lib` (above), and the
build checks the notes with `readelf -n`. `DANGER_BRANCH_PROTECTION=off` builds without them with the
stable rustc. On x86-64 there is no CET (IBT or shadow stack) note. Building for x86-64 needs
`rustup target add x86_64-unknown-linux-gnu`. `tests/cabi.rs` links a C host
(`tests/fixtures/cabi/host.c`) and a program with no libc and no C runtime (`freestanding.c`), and
runs the x86-64 one under `qemu-x86_64` on other machines.

`danger plan FILE.dg --emit-runtime --emit obj|staticlib -o OUT` builds a plan's runtime machine the
same way, with a header for its five calls and an allocator that the host gives it
([docs/plans.md](plans.md#generated-runtime-for-c)).

### A runtime that a host links

`danger build FILE.dg --lib [-o librt.a]` writes the native program as a static library, with the
rustc backend, sealing every non-exported symbol (including discovering `#[no_mangle]`/`#[export_name]`
items expanded from macros) and writing `librt.a.exports` (sorted global symbols) and `librt.a.h`
(a C99/C++ header declaring the `rt_*` entries) beside it. It prints nothing while it runs. Its C entries, for `rt.dg` with stem `rt`:

| Entry | Does | Returns |
|---|---|---|
| `int rt_start(void)` | spawns every process and returns at once | 0, or -3 if already running |
| `int rt_join(void)` | waits until every process that is not `daemon` ends, then ends the run (its daemons are cancelled); after a shutdown, returns at once | the run's status: 0, or -4 if a process panicked; -3 if never started |
| `int rt_shutdown(int mode)` | `0` drain: refuses new posts, waits until every post is taken in and every process waits with nothing to do, then cancels. `1` cancel: cancels at once. Returns once every thread ended | the run's status, -1 for a bad mode, -3 if not running |
| `int rt_cancelled(void)` | | 1 once a shutdown has cancelled |
| `int rt_post(uint32_t pid, const uint8_t *msg, size_t len)` | puts a message in a process's mailbox, as from the host | 0, -1 no such mailbox, -2 malformed message, -3 not running |
| `int rt_call(uint32_t pid, const uint8_t *msg, size_t len, uint64_t *reply)` | posts as `rt_post` does, from a pid of the call's own, and waits until the process sends to that sender (`mailbox<M, reply R>`, and `X from caller => { send to caller: r; }`), for a process whose `R` is an integer or a `bool` | 0 with `*reply` set (a signed `R` sign-extended), -1 no such mailbox or none that replies a word, -2 malformed message, -3 not running, or a shutdown's cancel came first: it wakes every waiting call at once |
| `int rt_call_bytes(uint32_t pid, const uint8_t *msg, size_t len, danger_put put, void *slot)` | posts as `rt_call` does for any process whose reply `R` has a wire form, and hands the encoded reply bytes to `put(slot, bytes, len)` before returning | 0 with `put` called once, -1 no such mailbox or none with a wire-form reply, -2 malformed message, -3 not running or cancelled |
| `uint32_t rt_pid_PROC(uint32_t index)` | the pid of `PROC[index]` | the pid, or `UINT32_MAX` |
| `int rt_danger_start(void)` | `rt_start` then `rt_join`, which the native program's `main` also calls | as `rt_join` |

A cancel stops each process at its next step, or in the wait it is in (a `receive`, a lock, a
`wait`): a process that holds a lock releases it as it unwinds, and the cancel shows to the host
only as `rt_cancelled()`. A run ends by itself (`rt_join` returns) or by `rt_shutdown`; either way
`rt_start` then starts the program again from its first state, and until then `rt_join` gives the
ended run's status. So a host stops with `rt_shutdown(0)` and then `rt_join()`, or `rt_join()` alone
for a program that ends by itself. `rt_danger_start` is `rt_start` and `rt_join` in one call, for a
host that gives the program its thread. A message is posted in the wire form: integers little-endian at their width (`usize` and
`isize` as 8 bytes), a `bool` as one byte, an enum as a `u32` variant index and then its fields, a
struct or tuple as its fields in order, an `Option` as a `u8` tag and then the value, a `Vec` or
`String` as a `u32` length and then the items, and a `Pid` as a `u32`. The host sends as the pid
after the last process.

On aarch64 Linux every object of the archive carries the `GNU_PROPERTY_AARCH64_FEATURE_1_BTI` and
`_PAC` notes, so a host that links with `-z force-bti` keeps them: the program and the standard
library are compiled with `-Zbranch-protection=bti,pac-ret`. That takes a nightly rustc with
`rust-src` (`rustup toolchain install nightly --component rust-src`, or `DANGER_NIGHTLY_RUSTC`),
which builds the standard library once into the shared cache. The build checks the notes with
`readelf -n`. `DANGER_BRANCH_PROTECTION=off` builds without them.

`--libc musl` builds the archive for `ARCH-unknown-linux-musl`, with a standard library built for it
the same way, so that a host linked with musl finds no glibc-only name such as
`open64`. The host gives `_Unwind_*` (libunwind), as it does for C++.
`tests/fixtures/hosted/life_musl.c` is such a host, linked statically against Rust's own musl.

`danger emit FILE.dg --abi cpp` writes these entries as an `extern "C"` block, with typed wrappers
that write the wire form: `rt_post_PROC_VARIANT(index, fields..)` for an enum mailbox,
`rt_post_PROC(index, msg..)` otherwise, and an `enum class MsgTag`; for a process that replies a
word, `rt_call_PROC_VARIANT(index, fields.., uint64_t *reply)` too. Up to 64 calls wait at once;
another waits for one of them to end. A drain does not wait for a call's reply: a call that no
process answers ends with -3 at the cancel that follows (`fixtures/hosted/calls.dg`, `calls.cpp`). It also writes the C prototype of
each `effect` that the host implements (an array argument as `const T *`, an array or tuple result as
out-parameters).

The program reaches its host through effects (below), or through `#[native] extern "C" { .. }`
blocks with a `#[model]` twin, and the host calls `#[no_mangle] pub extern "C" fn` items of the file.
`crates/dangerc/tests/fixtures/hosted/` holds the C++ hosts that `tests/hosted.rs` links: `life.cpp`
posts from four threads, drains, cancels and starts again.

### Effects bound to a spec action

```
effect keeper_multi(p: u64, v: u64) -> u64 by Keeper.multi returns last;
```

declares a call that the host performs, and the spec action that says what it may do. The effect's
parameters are the action's first parameters, by name and type. The action's remaining parameters
are the host's choices: the checker tries each value of their domains that passes the guard, so
every answer the spec allows. `returns VAR` names the spec variable whose value after the step is
the result; without it, the result is the last choice (or the tuple of the last ones, for a tuple
result). A result is an integer, a bool, an array of them, or a tuple of up to 12 of those, which
pass as words; or any other owned value of `String`, `Vec`, `Option`, `Result`, `Box`, `char`,
tuples, arrays and the file's own structs and enums (without generics), which crosses in the wire
form of a post (a `char` as a `u32`, a `Result` as the enum `Ok` 0, `Err` 1). Such an argument is
`const uint8_t *NAME, size_t NAME_len`, and such a result comes back through the last two
parameters, `danger_put put, void *slot`: the host calls `put(slot, bytes, len)` once before it
returns, and the call copies the bytes. An answer that is missing, malformed or longer than its
value panics the calling process (`fixtures/hosted/rich.dg`, whose `rich.cpp` reads and writes the
form by hand). The trace writes these values as `danger replay` reads them: a struct as an object of
its fields, an enum variant as its name or `{"Variant": ..}`, a `Result` as `{"Ok": ..}` or
`{"Err": ..}`, an `Option` as `null` or its value. A parameter of a bound action may have no domain (`v: u64`); such an action is taken only
through its effects. A typed choice that the guard fixes by an equality among its top-level `&&`s
(`out == ver[p]`) is computed and checked against its domain, not looped over, so a call costs only
the choices the guard leaves free (`fixtures/hosted/pinned.dg`). A typed integer choice over a range
that the guard bounds (`out >= lo && out < hi`, `out <= ver`, either way round) is looped over the
range cut by those bounds. Under a `||` whose every side fixes or bounds the choice
(`out == a || out == b`, `(out < 3 || out > top)`), it is looped over the union of what each side
leaves, each value once; bounds beside the `||` cut each of its ranges. The guard is still checked
for each value, so a bound it reads loosely costs time, not answers (`fixtures/choices/narrowed.dg`).
An expression in a bound or an equality may name earlier choices, not later ones. The spec's state may be of any
size, with params as array lengths (`fixtures/hosted/big.dg`). A domain or guard reads a word of the
state by value and anything else by reference, or as a copy where it borrows it (`f(&v)`), in the
checker and in replay alike.

`restarts N;` (or `restarts N keeps NAME, ..;`) lets the whole program crash and start again, up
to N times, at any step: every proc starts again from its first statement with fresh locals, every
`shared` item takes its first value, the network is empty and no lock is held. The state of each
spec that effects are bound to (the service outside the replica), all `aux` state (what was
observed) and the `shared` items that `keeps` names (a disk) outlive it. A restart is a step of the
unfair `#[environment]` proc `restart`; `aux __dg_restarts` counts them. `danger check` and `danger
test` answer for it, and `danger prove` refuses the file (`fixtures/hosted/restart_ack.dg`: an ack
given while the write is only in memory is lost).

In the model, a call to the effect is one step under the spec's lock: it fails when no answer is
allowed, which is a bug. An effect declared with `waits` before its `;`
(`effect w_sync() -> u64 by Watch.sync waits;`) is a call that waits instead: the step is taken only
when the action allows an answer, and until then the proc is blocked, as at a `lock .. until`. A
state where every proc is blocked is a deadlock. A proc that makes such a call is strongly fair,
as a receive is, unless it is `unfair` or a `fair` item says otherwise
(`fixtures/hosted/waits.dg`: a sync reply that may not overtake a watch event a pump delivers). A spec action that no effect is bound to is the environment's step (an expiry, a lost
message, another client): the model adds the `daemon unfair` proc `SPEC_env`, which, whenever such an
action is enabled, may take it with any of its choices, in one step that takes and releases the spec's lock (an
`#[environment]` proc), so it can stop moving but never stop with the lock held. Its parameters need domains. Being unfair,
it is never made to move, so no liveness claim rests on the environment; one that should binds an
effect to the action and calls it from a fair proc. A bound action is taken
only by its effect's calls, and the native build has no `SPEC_env`. In the native build and the `--lib` build it calls the host's `extern "C"` function of the
same name. With `DANGER_EFFECT_TRACE=FILE` the native program writes each call, in the order the
calls happen, as `{"effect": "keeper_multi", "args": [0, 7], "result": 3, "pid": 1, "t": ..}`. A
call is written `let x = eff(..);`, `place = eff(..);` or `eff(..);`
(`fixtures/hosted/effects.dg`).

`danger replay FILE.dg --trace T.jsonl` takes each `effect` line as a step of its action, from every
spec state that the steps before allow: the line passes when some answer that the action allows gives
its `result`, and the replay fails at the first that none does.

#### What the library exports, and how a host links it

The archive exports the Danger C ABI and nothing else. Its defined global symbols are exactly:

- `STEM_*`, the entries that Danger generates (`STEM_danger_start`, and any other `STEM_` entry);
- the file's own `#[no_mangle]` items (`fn` or `static`), and each `#[export_name = "NAME"]` item as
  `NAME`, either also written `#[unsafe(..)]`.

Every other definition is a local symbol: the program's own Rust functions, `std`, `core`, `alloc`,
`compiler_builtins` (whose weak `fmaf128`, `__floatunditf` and the like would otherwise stand in for the
host's), `panic_unwind`, `rust_eh_personality`, the allocator shim (`__rust_alloc` and the rest) and
every dependency crate. The list is generated from the native source on each build, never kept by
hand: an item that a `cfg` leaves out is not exported, and an item that a macro expands to is not seen.
Undefined references stay as they are: libc, `pthread`, `_Unwind_*` (the system unwinder, which C++
shares), and the host functions of the `extern "C"` blocks, which the host defines. Weak references
(`__cxa_thread_atexit_impl`, `__dso_handle`) stay weak.

Rust's `staticlib` is an archive of every crate's objects with their symbols as the crates left them,
and hidden visibility would not help, since a hidden global is still one name to a static link. So the
build seals rustc's archive, whichever backend compiled it: a partial link (`ld -r`, with `-u` for each
export) of the objects that the exports reach into one relocatable object;
`objcopy --keep-global-symbols` on it, which also drops the section groups (a COMDAT group such as
`DW.ref.rust_eh_personality` would otherwise let the host's link keep one library's copy for both) and
the bitcode that rustc embeds for its own LTO; a check that the object's defined globals are exactly
the exports; and an archive of that one object. The tools are the toolchain's `rust-lld` and
`rust-objcopy` (in `$(rustc --print sysroot)/lib/rustlib/HOST/bin`), which handle every ELF target, or
else `ld.lld`/`ld` and `llvm-objcopy`/`objcopy` on `PATH`. `danger build --lib --verbose` prints the
exports, and `nm -g --defined-only libSTEM.a` shows them.

`danger build FILE.dg --lib --backend llvm` builds the archive from Rattle's MIR of the native program
instead (`scripts/rattle-build.sh --staticlib`): mir-llvm emits the crate's exports under their C
names, and the object holds the program, mir-llvm's hosted runtime without its `main`, and a
`.danger.mir` section whose first line is `rtm-sha256 HEX`, the SHA-256 of the crate's MIR that
`compile.sh --mir-sha256` checks again just before it compiles that file, followed by the SHA-256 of
each of the crate's functions (`mir-llvm digests --erase-unwind`). The native source is built with
`#![panic(unwind)]`, since a cancel unwinds a waiting process, and with a `main` that nothing calls,
since only a crate with one gets Rattle's default allocator. The archive is sealed as above.
`--verbose` prints the MIR's hash. It needs a toolchain whose mir-llvm has `digests`, clang-19 and
ld.lld; `--libc` goes with the rustc back end only.

So a host may link several Danger libraries and other Rust static libraries, each with its own std,
into one binary, with `-Wl,--whole-archive` or without, with LTO or without:

```sh
c++ host.o libalpha.a libbeta.a libother_rust.a -lpthread -ldl -o host
```

- Each library calls its own std. Its global allocator is its own (`System`, so libc `malloc`, which is
  the process's: a host that replaces `malloc`, with jemalloc for example, serves Danger's
  allocations too), and a `#[global_allocator]` in another Rust library neither replaces it nor is
  replaced by it.
- A panic that reaches a Danger `extern "C"` function aborts the process at that boundary (rustc's
  `extern "C"` cannot unwind): it never unwinds into the host's `catch`. A panic that the library
  catches itself uses its own, local personality routine. A host function that Danger calls must not
  throw.
- Thread locals, of the program and of its std, are the library's own.
- Pass the library in the link as an archive or as its one object (`ar x libSTEM.a` gives `danger.o`);
  the host's `--gc-sections` still drops what it does not reach, since every function keeps its own
  section.

`crates/dangerc/tests/lib_symbols.rs` checks all of this: a C++ host links two Danger libraries and a
foreign Rust library built by another rustc release, plain, with `--whole-archive`, `--gc-sections`,
LTO, gold and lld where the compiler has them; `nm` refuses any other export, and refuses rustc's
unsealed archive of the same source, of which two do not link.

### Host locks: order, blocking requests and a C++ trace

A model of a server's own threads states its locking with the words the compiler checks
(`docs/syntax-v3.md`, S6):

```
effect keeper_multi(op: u64) by Keeper.multi blocking;        // the host's call may take unbounded time
shared merge_mutex: Mutex<u64> level 70 held across s3_put "a merge uploads under it" = 0;
#[host("sync->mutex")]
shared parts: [Mutex<u64>; NP] level 50 ascending = [0; NP];  // several held, by rising index
shared lanes: Semaphore level 40 = 16;                        // acquire lanes { .. } holds a unit
shared state_mutex: Mutex<u64> level 20 = 0;
```

A `blocking` effect called while a leveled lock or a semaphore's units are held is a compile error,
unless that lock lists the effect in `held across E, .. "WHY"`. The reason is required. Each such
exception is printed on stderr by every command that reads the file
(`note: FILE:LINE: `merge_mutex` may be held across blocking `s3_put`: WHY`) and is in the JSON of
`check`, `test`, `audit` and `prove` as `"held_across":[{"file", "line", "lock", "effects", "reason"}]`.
A `waits` effect stays banned under a leveled lock, with or without the exception: it is a wait in
the model, which the level order needs to exclude.

`danger locks FILE.dg [--json]` lists every lock (kind, level, array order, capacity, `#[host]`
name, exception), the blocking effects, each nesting the processes write (`outer`, `inner`, process,
line), and each call of a blocking effect that an exception lets through. For a semaphore it sums,
over every process that acquires it, its members times the most units one acquire takes: `demand`.
`contended` is `demand > capacity`, where some user waits for a unit. Every user is in the model, so
the checker accounts the units across all of them, not per plan.

`--plan EXECUTOR.dg` (repeatable) adds the statements of a plan executor whose
`share lane capacity(C) pool(P) semaphore(NAME);` names a semaphore of the model
([plans.md](plans.md#lanes-shared-by-concurrent-statements)). The executor's capacity must equal the
semaphore's, or the command fails. Any number of statements may run, so a plan with a held value adds
`C` units to `demand`, and the semaphore's `plans` lists each executor, its held values and its
`user`s. The `user`s stand for code outside plans, such as the model's own processes, so they are
listed and not added again.

`danger locks FILE.dg --trace TRACE.jsonl [--json]` holds a host's lock events against the same
rules. One JSON object per line:

```
{"thread": 7, "op": "acquire", "lock": "merge_mutex"}
{"thread": 7, "op": "acquire", "lock": "parts", "index": 3}          an element of an array
{"thread": 7, "op": "acquire", "lock": "lanes", "n": 1}              units of a semaphore (default 1)
{"thread": 7, "op": "acquire", "lock": "parts", "index": 1, "try": true}   a try_lock that succeeded
{"thread": 7, "op": "begin", "effect": "s3_put"}
{"thread": 7, "op": "end", "effect": "s3_put"}
{"thread": 7, "op": "release", "lock": "parts", "index": 3}
```

`thread` is a string or a number, `lock` the model's name or its `#[host]` name. An `acquire` is
written when the thread asks for the lock (before it waits) or once it has it; the rules read only
what the thread already holds. A `try` acquire never waits, so it is held but in no order. The rules,
each a `rule` in the answer: `order` (a nested lock has a strictly lower level; an element of an
array nests only in an `ascending` array, at a higher index), `self` (a lock taken again by its
holder), `exclusive` (a lock another thread holds), `capacity` (more units out than the
semaphore's capacity: the host has more than the model), `blocking` (a blocking effect begins under a
leveled lock that does not say `held across` it), `wait` (a `waits` effect under a leveled lock),
`inside-effect` (a lock taken inside an effect, which the model makes one step), `release` and `end`
(of what the thread does not hold or did not begin). It exits 0 when every event keeps them
(`KEPT: N events of T threads ..`), 1 at the first that breaks one, with its line, its thread, the rule
and what the thread held (each with the line that took it), and 4 for a line that is not an event of
the model's words. Release order is free: a C++ `unique_lock` may unlock out of nesting order.

`danger locks FILE.dg --header OUT.h` (or `-` for stdout) writes a C++ header from the same table:

| Macro | Put it on | Clang checks |
|---|---|---|
| `DANGER_LOCK_ORDER_<lock>` | the declaration of a mutex member | `acquired_after` every leveled scalar mutex of a higher level in the same class (`-Wthread-safety-beta`) |
| `DANGER_LOCK_AFTER_<lock>_<Class>`, `DANGER_LOCK_BEFORE_<lock>_<Class>` | the same declaration | `acquired_after` the higher, `acquired_before` the lower mutexes of another class, by qualified name (`GLOBAL`: the locks in no class) |
| `DANGER_EXCLUDES_<effect>` | the function that performs a blocking effect | `locks_excluded` every leveled scalar mutex in no class without `held across` it (`-Wthread-safety`) |
| `DANGER_EXCLUDES_<effect>_IN_<Class>` | a method of `Class` that performs it | the same, for the members of `Class` |
| `DANGER_BLOCKING_EFFECTS(X)`, `DANGER_HELD_ACROSS_<lock>(X)` | X-macros | |

and, in `namespace danger::locks`, `enum class Lock`, `lock_names`, `lock_levels`, `enum class
Effect`, `effect_names`, `effect_blocking`, and `may_take(held, taken)`, the order as a `constexpr`
function for a run-time check (a strictly lower level, across classes).

`--guards` (with `--header`) adds each scalar mutex as a C++ type after the same text:
`danger::locks::Mutex<L, Host>` refuses at run time an acquisition out of the model's order and
`danger::locks::Blocking<E, Host>` a blocking effect under a lock not held across it, against the
locks the thread holds through the header; `DANGER_MUTEX_<lock>(Host)` declares the member, and
`danger::locks::Guard` holds one where Clang sees it. See [host.md](host.md#the-locks-as-c-types).

A lock `gated by CV` (`shared parts: [Mutex<u64>; NP] level 60 ascending gated by part_free = ..;`,
with `condvar part_free;`) notifies `CV` after each of its releases: in the model, every
`lock g = parts[i] { .. }` ends with `notify_all part_free;`, so a waiter on `part_free` that checks
what the holder did is woken by the release itself, and `part_free_lost_wakeup` says whether any
is lost. Its block may not `return`, `break` or `continue` out, nor `wait`, since each would
release it with no notify after. Its C++ type is `danger::locks::GatedMutex<L, Host, Backing,
Nests>` (`danger::locks::gated::<lock><Host>`, and `DANGER_MUTEX_<lock>` for a scalar):
`unlock()` releases the backing lock and then notifies the gate's condition variable under the
gate's mutex, and `lock_unless(stop, deadline)` tries the lock and checks `stop()` under the gate's
mutex before each sleep, so no release is missed and no tick is needed; `wake()` sends the waiters
back to `stop()` after the caller changed what it reads (a cancellation). `Nests` is true for an
`ascending` array, whose elements a thread may hold several of.

A lock is the member of a C++ class when it says so:

```
#[host(class = "Replica", name = "alloc_mutex")]
shared alloc: Mutex<u64> level 45 = 0;
#[host(class = "KeeperSessions", name = "mutex")]
shared sessions: Mutex<u64> level 36 = 0;
#[host(class = "Replica")]                  // the member `session_mutex`: the model's name
shared session_mutex: Mutex<u64> level 12 = 0;
```

Its trace name is `Replica::alloc_mutex`. `DANGER_LOCK_ORDER_session_mutex` is
`acquired_after(alloc_mutex)`, the members of its own class, which always compiles.
`DANGER_LOCK_AFTER_sessions_Replica` is `acquired_after(Replica::alloc_mutex)`: Clang accepts a
qualified member of another class and orders it across objects, but only once that class is
complete. So for each pair of classes put the macro on the class declared later:
`Mutex mutex DANGER_LOCK_ORDER_sessions DANGER_LOCK_AFTER_sessions_Replica
DANGER_LOCK_BEFORE_sessions_Replica;` in `KeeperSessions`, declared after `Replica`. A lock with
`#[host("NAME")]` or no attribute is in no class and is named as written. Clang cannot say that no
member of *another object* is held at a call (`locks_excluded(Replica::m)` on a free function
matches no object), so the exclusions are per class, and a blocking call under another class's lock,
an array element or a semaphore's units is for `--trace` to find. The compiler's own locks (the host
forms' `__host`) are in no table, header or trace. `tests/locks.rs` compiles a header of one class and
one of two with Clang, when one is installed, and shows the warnings fire on code that breaks the
order or calls the blocking function under the lock.

`danger host FILE.dg --header OUT.h [--locks-include "PATH/HostLocks.h"]` writes the model's cells,
anchors, tasks and jobs as C++ types in `namespace danger::host`: `cell::NAME<Host>` (one atomic word
with compare-and-swap transitions, or a struct under a mutex past 64 bits), `cell::NAME<Host, Mutex>`
for a cell `guarded by` a mutex (its members take the held mutex and are `requires_capability` of it,
so the locks header of `--guards` is included by `--locks-include`), `Anchored`, `Task` and `Job`, and
the `DANGER_CELL_<cell>` and `DANGER_ANCHOR_<anchor>` member macros. A `stop S;` of the model is
`StopSource<Stop::S, Host>` (`DANGER_STOP_<stop>`): `stop()` ends every wait `unless S` that runs or
comes later, and such a wait is `[[nodiscard]] bool wait_W(..)` (false: stopped, or past its
deadline, for `wait_W_until(.., deadline, ..)`). An atomic cell has waits too, woken by its
`notifies` transitions. A wait with no deadline under a leveled lock it does not release calls
`Host::unguarded(Cell)`; the optional hooks `Host::waiting`, `woke`, `notified` and `stopped` trace
each sleep, end, notify and stop. Each `effect E(..)` is `danger::host::effect::E<Host>(perform, args..)`: it records
`Host::begin(Effect::E, args, count)` and `Host::end(Effect::E)` around `perform(const
Performing<Effect::E> &, args..)`, the host's implementation, whose token only it makes. A cell's
`budget B: V <= BOUND;` is `danger::host::budget::B` (`count(cell)`, `bound(cell)`, `within(snapshot)`):
each transition that changes what it reads checks it, and over its bound calls `Host::over_budget(Budget::B,
count, bound)` and, unless `NDEBUG`, aborts; an effect a transition `counts` is `effect::E<Host>(cell, perform,
args..)`, which takes the transition first. See
[host-emit.md](host-emit.md); `tests/host_emit.rs` compiles one with Clang under ClickHouse's warnings.

`danger trace check FILE.dg TRACE.jsonl [--json]` checks a host's trace against what the model
declares: the lock and effect events as `danger locks --trace` replays them, each effect's `begin`
with its `args` as the model declares them, and the events of the emitted types (`transition`,
`refused`, `wait`, `woke`, `notify`, `activate`, `schedule`, `deactivate`, `job_start`, `job_end`,
`anchor_release`, `stop`), each with the `name` of one of the model's. It exits 1 at the first event
that names what the model does not declare (rule `undeclared`) or breaks a lock rule, and 4 for a
line that is not an event.

What is proved and what is checked: the order rules are checked at compile time, and with them no
set of threads waits for one another on locks or semaphores, for any number of threads, elements or
units (S6, `proofs/src/LockRanks.antt`), which `danger prove` reports as its `deadlock` verdict
when every wait of the model is for a lock or units. That a semaphore's waiters are served fairly is not: write a `property` with fairness
for that. A trace replay checks one run of the host; it says nothing of the runs it did not record.

### Model modules in a Rust package

Start with `danger`. It inspects the current package without invoking Cargo or contacting a host. An otherwise ordinary Rust file saved as `.dg` does not count as a model. A virtual workspace has no root package. Run `danger` inside a member or select a package with `-p NAME`.

With a standard installation, `danger check` checks the default case of each discovered model under `src/` locally, using Rust. Each file runs in isolation. `danger test` compares every declared case with its expected outcome. An intentionally broken default fails `check` even if `test` expects that failure. To run Cargo alone, use `danger check --cargo` or `danger test --cargo`.

From [gzippy’s Danger branch](https://github.com/JackDanger/gzippy/tree/danger), try the following commands.

```sh
danger check
danger test --list
danger test
danger check --module priority_dispatch
danger check --variant reverse_priority
```

The last command deliberately fails and prints a counterexample. `--module` accepts a full module path, source path or unique short name. A unique `--variant`, `--model` or `--spec` also selects the module. If the selection is ambiguous, use `--module` to choose.

Danger checks every model that calls nothing outside its file locally, and says so. Where a Rattle toolchain or build host is configured, a model that needs its package goes to the MIR explorer instead: one with cross-module calls, Cargo dependencies or Danger operations inside ordinary Rust functions that the local checker cannot follow. This checks modules in the parent crate and can send sources to that host. It requires the [Danger fork](rattle-fork.md). A pass of that explorer [stands only for what it was compared on](explorer.md#passes-the-mir-explorer-cannot-give), and the local checker does not see undefined behavior or heap leaks in the Rust code that a model calls. Specify `--explorer local` or `--explorer mir` to choose one for all models. Danger never retries a failed MIR run with a weaker local check.

You can preview the [mixed example](../examples/mixed_cargo) and check it without setting up a host. Only the last command requires the fork.

```sh
danger test examples/mixed_cargo --list
danger check examples/mixed_cargo --module work_queue --spec WorkAccounting
danger test examples/mixed_cargo
danger run examples/mixed_cargo --backend llvm --on-host
```

For an ordinary Rust executable, request MIR explicitly with `danger check --explorer mir --bin NAME`. The explorer starts at `main`. A Rust type check alone gives no schedule verdict.

## Consume results from an agent or CI

`danger help language` prints the `.dg` language on one page, and `danger help agents` the workflow for agents. For text to paste into your own project, see [agent-quickstart.md](agent-quickstart.md).

Run `danger check --json` for one result on standard output. The report format leaves the choice of checker unchanged. Use `danger check --cargo --json` to type-check Rust in a mixed package. For Cargo’s own stream of structured messages, use `danger check --message-format=json` instead.

`danger check --workspace --all-targets --json` checks a whole Cargo workspace. It keeps Cargo’s exit code, usually 101 for a compiler error, and captures its output in `stdout` and `stderr`. A successful type check reports `type_checked`. It gives no schedule verdict.

Model commands with `--json` also write one object. Capture standard error separately for setup diagnostics. The following example uses `jq` to require every expected verdict, including slow cases.

```sh
danger test counter.dg --json > results.json &&
  jq -e '.complete and .failed == 0 and .passed > 0' results.json
```

| Request | Fields to inspect |
|---|---|
| `test --list --json` | `planned`, `skipped`, `deferred` and `cases[]`. No checks run. |
| `test --json` | `outcome`, `exit_code`, `passed`, `failed`, `skipped`, `deferred`, `complete` and `results[]`. Each result includes `expected`, `matched`, `outcome`, `verdict`, `states`, `elapsed_ms` and `replay`. |
| Several models, `check --json` | `kind: "model_checks"`, `explorer`, `passed`, `failed`, `complete` and `results[]`. Each result has a module, mode, state count and replay arguments. Only a clean sweep reports an aggregate `pass`. Inspect each result for failures, incomplete searches or errors. |
| One model, `check --json` | `overall`, [`claims[]`](#claims), `outcome`, `verdict`, `states`, `exit_code`, `stdout` and `stderr`. Setup failures have an `error` field. |
| Cargo `check --json` | `kind: "type_check"`, `compiler: "cargo"` and `input` naming the manifest. `library` is true for `--lib` and null otherwise because Cargo can select many targets. Both `verdict` and `states` are null. |
| Standalone type check, e.g. `danger check lib.rs --json` or `danger check math --lib --json` | `kind: "type_check"`, `compiler`, `library`, `outcome`, `exit_code`, `stdout` and `stderr`. Success is `type_checked`. Both `verdict` and `states` are null. |
| `doctor --json` | The CLI version, `ok` and `checks[]`. Use `--backend NAME` to require a particular compiler. |

Compiler locations from a Rattle host refer to local files. If preprocessing changed a file, the diagnostic points to the prepared copy so the line and column still match.

`check`, `test`, `audit` and `prove` also take `--brief`, which gives one object of the same shape for every command: `version`, `command`, `outcome`, `exit_code`, `open`, `next` and `full`. `open` lists everything left to do, such as a claim, a case, a break or a lemma. Each entry has `kind`, `claim`, `outcome`, `reason` and `next`; a mismatched test case uses `outcome: "mismatch"` and keeps its `replay`. `accepted` lists accepted breaks, claims, lemmas or cheats when any exist. `open` and `next` are always arrays. `full` is the command that prints the whole report, with its traces. A folder's brief answer lists each model under `models` and tags its open items with `file`.

For `prove`, both JSON forms keep `limits` for restricted proof certificates. Keep all entries for each claim. For example, one proof may cover every worker count until overflow and another may allow wrapping at two workers. Each entry names the claim, the parameter values held `fixed`, the arithmetic model, whether the proof survives panics, and its dependencies and bounds. A fixed `N` limits the proof to that size. With `until_overflow`, the proof stops at the first overflow. Check the scope of the separate `overflow` claim before applying it to a larger model.

For model commands `version: 1` identifies the report format. `next` lists the commands that test a pass further, and `not_checked` names the claims that the run did not try: the lemmas, which only `danger prove` reads, and the claims of each `spec`, which `--spec NAME` checks. `warnings` lists faults in how the model is written, each with a `line` and a `text`, such as `aux` code that is not one step with the lock before it. A `replay` array is a complete argument vector for `danger check`. Pass it directly to a subprocess from the same directory. To request JSON as well, insert `--json` before the first `--` separator or at the end if there is none. For example, this replays the first deliberately broken counter case.

```python
import json
import subprocess

with open("results.json") as report:
    results = json.load(report)["results"]
case = next(item for item in results if item["variants"] == ["racy"])
subprocess.run(case["replay"], check=False)
```

`test` exits zero when all executed cases match, including an expected counterexample. `complete` means every planned expectation got a verdict and none were skipped or deferred. Check both `complete` and `failed`. A valid result can still disagree with its expectation.

A local `pass` with a nonzero `cut_states` holds only inside the model's `constraint`s: that many states broke one, were checked, and were not searched past. `outcome: "vacuous"` has a null verdict. Nothing failed, but the model has no process or a `leads_to` listed in `vacuous` never triggered. A vacuous case does not satisfy `expect [] => pass`.

A claim written as an implication, `!GUARD || CLAIM` (or `GUARD == false || CLAIM`, or several
guards), holds wherever its guard is false. `danger check` asks each guard of every explored state,
and names each claim whose guard none made true in `untriggered`, with a line
`UNTRIGGERED: `CLAIM`: its guard `GUARD` is false in all N states` and a claim reason that ends
`but its guard .. held in none of them`. The run still passes: a scenario may leave a claim for
another. `--strict-vacuity` makes each such claim undecided (`outcome: "vacuous"`, exit 2). A
guard that reads only variants, params and constants (`SCEN != 6 || ..`, `probe == false || ..`)
turns the claim off on purpose and is never reported. So does a `leads_to` whose left side is a
conjunction with such a part (`(RGL == 1 && x == 0) leads_to ..`): where that part is false, the
property holds at once and is not reported as never triggered.

### Boolean proof certificates

Save this query as `contradiction.smt2`.

```smt2
(set-logic QF_UF)
(declare-const p Bool)
(declare-const q Bool)
(assert (or p q))
(assert (not p))
(assert (not q))
(check-sat)
```

```sh
danger certificate contradiction.smt2 --export cvc5 --receipt receipt.json
danger certificate contradiction.smt2
danger verify-receipt receipt.json contradiction.smt2
danger lock .
danger lock . --check
```

Only the export needs cvc5. The checker represents the valuations of up to
six Boolean constants as bits in a word. It matches assumptions to assertions
by truth table and checks that each step follows from the named earlier
premises for every valuation. It requires a final empty clause and rejects
unknown rules, holes and unsupported syntax. The rule names select supported
step shapes. The checker validates logical consequences instead of enforcing a
specific pivot order. [BooleanCertificate.antt](../proofs/src/BooleanCertificate.antt)
proves the per-valuation implication and empty-clause rules.

The receipt embeds the checked proof. The lock records digests of each paired
`.smt2` and `.smt2.alethe` file and replays those proofs on every scan. An ordinary
`--receipt` checks digests only. A self-digest cannot authenticate a producer.
For a standalone SMT file the command establishes unsatisfiability of the supplied query. It does not
establish that the query covers a particular Rust or Danger program.

### Replay a Rust dependency contract without an SMT solver

Danger supports two solver-free certificate formats in `FILE.alethe`:

1. **RUP certificates (`danger-rup-v1`)** for full bitvector and array Rust contracts (`#[requires]`, `#[ensures]`, `#[decreases]`, overflow/panic safety sites, fixed-size arrays, slices, and modular callee summaries). Export them with `danger prove FILE.rs --certificate` or `danger certificate FILE.rs --export own`.
2. **Boolean Alethe proofs** for small pure Boolean files (up to six Boolean arguments, 512 tokens, and 64 KiB of ASCII) exported via `danger certificate FILE.rs --export cvc5`.

At the workspace root, replace `gate` with the member's directory.

```sh
# Bitvector and array contracts (no external solver needed to export or replay)
danger prove gate/src/lib.rs --certificate
danger prove gate/src/lib.rs --check --certificate
# Or directly, with an optional receipt:
danger certificate gate/src/lib.rs --export own --receipt gate.json

# Or for pure Boolean Alethe proofs via cvc5:
danger certificate gate/src/lib.rs --export cvc5 --receipt gate.json

danger verify-receipt gate.json gate/src/lib.rs
danger lock .
danger build --release --contracts --certified
```

By default, commit the source, `gate/src/lib.rs.alethe` and `danger.lock.json` together.
For a portable lock, run `danger lock . --embed` while the checked sidecars
are still present. This copies their proof text into the lock. Downstream
users can then run `danger lock . --check` and
`danger build --release --contracts --certified` with just the workspace
sources and lock, without copying the sidecars or installing cvc5.
Regenerating a portable lock requires the sidecars again.

Both commands regenerate each obligation from source and check the embedded
proof even when all digests match. Any sidecar still on disk must agree
byte for byte. This applies to `.alethe` certificates (both RUP and Boolean
Alethe). Ordinary `.proof` files still need to travel with the source for
digest checks.
The sidecar holds one complete proof per obligation (or per function for
Boolean Alethe) in deterministic order. Each has its own inputs and premises.
RUP certificates bind every obligation label, SMT-LIB2 query SHA-256,
bit-blasted CNF variable count, original CNF SHA-256, and strict RUP derivation;
replay regenerates the CNF deterministically with zero SAT search and rejects
missing steps, extra trailing clauses, unsupported commands/fields, or
tampered queries. Boolean Alethe replay matches each assumption against the
exact generated assertion. The combined certificate limit is 8 MiB. A failed
export leaves the previous sidecar in place.

The build regenerates each obligation from the locked input, replays every
step, and matches the source digests to the snapshot passed to Cargo.
Every file with a contract needs its own certificate. This mode does no
SMT search and enables no unchecked operations. It proves the specified
contracts only. Unannotated clients, the Rust compiler, and the deterministic
lowering into SMT-LIB2/CNF remain outside the proof. A digest detects drift
relative to a trusted lock. It cannot authenticate a lock that an attacker
can also replace.

### Digests

`danger digest FILE.dg..` prints two SHA-256 digests of each file: of its bytes, and a semantic one
of its tokens, with the items its `use` lines take from other files. A comment, a blank line or a
change of indentation changes no token, so it does not change the semantic digest; a name, a literal
or an operator does. Key gate results by the semantic digest and a comment-only edit to a pinned
file keeps them. The stamp that `emit --functions` and `--records` write ends with it. `--json`
prints `files`, each with `file`, `semantic` and `bytes`.

`danger digest FILE.dg --claim NAME [--spec S] [--model M] [--variant V].. [--prove] [-- OPTIONS]`
prints the digest of one claim's slice: what a check (with `--prove`, a proof) of that claim can read.
That is the claim; the state, the init and every action of the spec (of a process claim, every
process, `shared` and `aux`); the `model` block's constraints and the params' values once it is
applied; each variant the slice names, as on or off; every function, constant, type, `impl`,
`codes` or `names` constant and `record` function that these name, transitively; the `accept` of the
claim; the files that `#[path]` modules read; the OPTIONS after `--` (the run's `--max-states`,
`--explorer` and the rest, as written); and the SHA-256 of the `danger` binary. With `--prove`, every
invariant and lemma of the spec is in the slice, since the prover proves them together. An edit to a
definition that nothing in the slice names, to another claim, to another `model` block or to a
comment leaves the digest; an edit to anything in it moves it. `--claims` prints the digest of every
claim of the spec, and of `@run`, whose slice has every claim in it (the key of a whole run). The
digest of a claim keys what is true of that claim, and exactly the run of `danger check --only NAME`:
in a run of several claims, one that breaks stops the search sooner, so another claim's verdict may
read undecided where a carried one does not. `--units` adds what is in each slice, with a digest of
each part (`slice` in `--json`), to see why a digest moved. A gate records each result with its
digest and carries a result whose digest did not move. The slice is by name, and so errs on the side
of too much: a local that shadows a function reaches the function, and a top-level item that is not
a definition, a claim or a `model` (a process, `fair`, `refines`, `use`, `mod`) is in every slice.

`danger check FILE.dg --spec S --model M --explorer local .. --record-calls SIDECAR` checks as usual
with a checker in which every top-level function notes the first time the search calls it, and then
writes SIDECAR: the run (file, spec, model, variants, options, binary, exit code), each function the
search called with a digest of it, and each claim's digest over its slice without the functions the
search never called that only other functions name. `danger digest --carry SIDECAR [FILE.dg]
[--claim NAME].. [--units] [--json]` exits 0 when every claim (or each `--claim`) of the recorded
run still has that digest in FILE, by default the recorded file, and 1 when one does not: run the
check again. `--units` names the called functions that moved. An edit to a step that the model never
dispatches carries; an edit to one that it does, or to a function it called that now calls another,
does not. Why that is sound is argued in `crates/dangerc/src/slice.rs`: on every state the search
worked on, the new program makes the same calls to the same unchanged functions. Only a spec without
processes is cut; a `const fn`, an `async fn` and an inlined function are never left out, and the
slices of `--prove` are the static ones.

A check's slice is taken after what the model fixes is folded: each param whose value is one literal
and each variant is a constant, so an `if` whose condition reads only those, literals, comparisons,
`!`, `&&` and `||` becomes the branch it takes, and a conjunct that is true on the model is dropped.
An edit to a scenario's branch of a dispatcher that every model calls, a new scenario, or the branch
of a variant that is off carries the models that never take it. These digests have a version of
their own (`slices v2` in the sidecar), so a sidecar that an earlier Danger wrote matches none. To
carry one anyway, pass the file it read: `danger digest --carry SIDECAR NEW.dg --from OLD.dg` checks
that each recorded digest is OLD's (a claim whose is not reruns) and then compares OLD's and NEW's
folded slices, both keyed by the binary the sidecar names: the answer carried is that binary's.

### One verdict per run

`--verdict` on `danger check`, `prove` or `test` prints one object, `{"verdict":..,"exit_code":..,
"command":..,"danger_exit_code":..,"claims":[..],"unproved":[..]}`, and exits with a code for each
verdict: 0 `pass`, 1 `violated`, 2 `incomplete`, 3 `refused`, 4 `invalid`, 5 `gave_up` (the solver answered
`unknown`) and 6 `work_limit` (a proof spent its work limit). Without it, `incomplete`, `gave_up` and `work_limit` all exit 2. The
verdict is read from danger's JSON, never from what the program printed: a checker writes its answers to a descriptor of its own and points descriptor 1 at stderr before the model runs, so whatever a model writes, by `println!`, `std::io::stdout()` or a raw `write(1, ..)`, goes to stderr, and the checker's stdout holds only danger's own lines.

### Variant gates

An `expect` states what a variant must do: `expect [no_cas] model small => violates Alloc.unique;`
says that variant `no_cas` breaks `unique` of `spec Alloc` under `model small`, and
`expect [no_cas] => unproved unique;` that the prover must not prove it with `no_cas`. A claim
that only one spec declares may go without its spec's name; `expect [] spec Alloc => pass;` names
the spec of a verdict that names no claim. `danger test` runs every `expect`.
`danger check FILE.dg --spec Alloc --model small --gates [OPTIONS]` runs the gates of that model
and spec whose verdict a search decides, one run each, with exactly those options and the gate's
variants (and `--until` the claims of a `violates`, as `danger test` adds); `danger prove FILE.dg
--gates` runs those that the prover decides, judged claim by claim as `danger test` judges them: a
`proved C given ..` gate needs a proof of `C` that rests on exactly the claims listed, which for a
proof by cases (`--cases`, or a spec with a `split`) is none, since it proves the claims together. Each prints `ok` or `FAIL` with the command that
replays it, and the exit code is 1 when any gate does not hold. `--json` gives
`{"matched","failed","gates":[{"line","variants","expected","matched","got","run"}]}`.

### Claims

A model check answers each [claim](claims.md) by name: every `invariant`, `transition`, `property`
and refinement, and `panic`, `overflow`, `deadlock` and `leak`. The text report gives each claim a
line, then says of each open one why it is open and what to do next. The last line sums up.

```
claims
  OPEN      lag       proved, every value of the params, given `overflow`  counters.dg:4
  OPEN      overflow  unproved  counters.dg:3

lag  counters.dg:4
  why: proved for runs of every length, given `overflow`, but `overflow` is not settled
  next: settle `overflow`

RESULT: INCOMPLETE, 1000000 states, 0 of 2 claims settled; `lag` proved given `overflow`
```

One run goes on [past the first failure](claims.md#after-a-failure), so it can print several traces.

With `--json` the same facts are in `overall` (`settled`, `accepted`, `undecided`, `refused`,
`broken` or `stale_acceptance`) and `claims[]`:

| Field | Value |
|---|---|
| `id`, `kind`, `file`, `line` | Which claim. `line` is null for a built-in one |
| `outcome` | `settled`, `accepted`, `undecided` or `broken` |
| `status`, `scope`, `given` | The [status](claims.md) of the answer shown, how far it reaches and what it rests on |
| `reason`, `next` | Why, and the one thing to do. `next` is null when there is nothing to do |
| `trace` | For a broken claim, the run that breaks it |
| `stuck` | For a failed proof, the step it could not get past. The program may never take it |
| `accepted` | The reason that the source gives for living with the gap |

`check` and `test` share these exit codes, and `exit_code` in the JSON is the same number:

| Code | Meaning |
|---|---|
| 0 | Every claim is settled or accepted. For `test`, every case that ran matches |
| 1 | A claim is broken |
| 2 | A claim is undecided: an incomplete, vacuous or interrupted search, or a failed proof |
| 3 | The checker refuses the program. A MIR pass that rests on [relaxed accesses](explorer.md#relaxed-accesses) is one case |
| 4 | The input or command line is not valid, or a tool is missing. No claim was tried |

Several models or cases give the code of the worst: 1, then 4, then 3, then 2. In `test`, a case that passes where a failure was expected counts as 1. Cargo and rustc commands keep the exit codes of those tools. `outcome` is `pass`, `fail`, `vacuous`, `incomplete`, `refused`, `replayed` or `error`. A null verdict establishes nothing.

`check --prove` looks through a small part of the state space first, since that finds most bugs fastest, then asks for proofs, and searches on only if a claim is still open. That last search stops at a million states unless `--max-states` says otherwise. The MIR explorer runs in full after the proofs.

For large safety-only local checks, add `--shards N` to run `N` hash-partitioned BFS worker processes on one machine, or launch each worker separately (including across machines sharing a filesystem) with `--shard K/M --shard-dir DIR` (`M >= 2`, `0 <= K < M`). Sharded checking supports symmetry reduction, `--max-states`, `--every-failure`, `--until`, and cross-shard shortest counterexample trace reconstruction; models with liveness claims require `--no-liveness`.

Use `danger check counter.dg --explorer mir --json -- --replay 0` to run a script of picks.
For a package with multiple models, select the model with `--module NAME`. The picks can
also be comma-separated in a file, as in `--replay @picks.txt`. For a local toolchain,
relative paths start in the directory where you run Danger. For remote replay, use
a path on the MIR host. Danger forwards the path without reading the file locally.

A successful script exits 0 with `outcome: "replayed"` and `verdict: null`, even if the
script ends before the program does. It cannot satisfy `expect [] => pass` or `--prove`.
A reproduced violation reports `fail` and a divergent script reports `incomplete`.
The separate `--by-replay` flag rebuilds states during a full search.

## Locate generated files

MIR test suites use one build-host session per model. Each expectation gets a fresh compiler process and output directory. In JSON, `elapsed_ms` measures the individual case on the host and excludes the shared connection and setup time. If a session ends early or a result is missing, the command exits with an error.

`danger emit counter.dg` prints the directory containing `counter.rs` and `src/check.rs`. `danger emit steps.dg --functions -o src/steps.rs` writes only the program's params, variants (as `cfg!(feature)` constants), constants, types and functions, with no runtime, so a production crate can include the decision functions the prover checked; a function that only a model can run is left out, and one that names the runtime is refused. `danger emit layout.dg --records cpp -o layout.h` writes every `record` of the file as a C++ header: its constants, `NAME_pack`, a getter and a `NAME_set_FIELD` for each field, `NAME_fits`, and a struct with `NAME_unpack`, in the namespace `--namespace NAME` (by default the file's stem and `_records`). A value too wide for its field calls `DANGER_RECORD_CHECK(ok, what)`, which throws `std::out_of_range` unless the includer defines it. `--records rust` writes the same functions as the program has, with the struct. `danger emit protocol.dg --abi cpp -o abi.h` writes, in one header, the codes (as constants, an `enum class`, `NAME_known` and `NAME_name`), every integer `const` and `param` with its value worked out, the constants that a `shape` changes in the namespaces `model` and `prod` (with `--prod FILE`, also those that FILE gives other values, as `danger lint --prod` reads it), the names of the processes (`procs`) and of the functions `--functions` writes (`functions`), and the records; a constant whose value it cannot work out is named in a comment. Its namespace is `--namespace NAME`, by default the file's stem and `_abi`. `--abi rust` writes the same as Rust, with `mod model` and `mod prod`, `PROCS` and `FUNCTIONS`. `--check FILE` with `--functions`, `--records` or `--abi` writes nothing: it exits 0 when FILE holds what the emit would write and 1, naming the first line that differs, when it does not. The stamp line counts, so a file that another danger build or another input wrote is stale. The second line of each file that `--functions`, `--records` and `--abi` write names the build that wrote it, `// Danger VERSION binary sha256 HEX; input FILE sha256 HEX; semantic sha256 HEX`, which `sha256sum` of the binary and of the input reproduce (and, when the file takes items with `use`, the digest of the text with them), so a gate can refuse a file that another `danger` emitted; `danger emit` writes the same line to `danger-stamp.txt` in the crate it prints. A param is a `pub const` in such a file and in a native build, so a param whose value calls a method that no constant may call (`find`, `collect`, `iter`, ..), a macro, a closure or a function that is not a `const fn` is refused at the param, before rustc sees it. Use the printed path because it is keyed by the source file. Use `danger doctor` to check the current runtime and cache. `DANGER_TARGET_DIR` moves Danger’s generated sources and checkers. `CARGO_TARGET_DIR` and `--target-dir` control ordinary Cargo outputs. Use `-v` for build timings. Set `NO_COLOR=1` to suppress terminal colors.

### Incremental build daemon

`danger build --backend rattle` keeps a local incremental Rattle daemon warm across edits. Manage running daemons with `danger daemon status` and `danger daemon stop [--all]` (passing `--all` stops daemons across target directories; omitting it scopes to `DANGER_TARGET_DIR` when set). Control memory and lifetime with `DANGER_NO_DAEMON=1`, `DANGER_MAX_DAEMONS` (default `3`, `0` = unlimited), `DANGER_DAEMON_MAX_MB` (default `2048`, `0` = unlimited), `DANGER_DAEMON_IDLE_SECS` (default `300`, or up to `1800` while at least half of the memory is free, or `60` under `/tmp`), `DANGER_DAEMON_TRIM_SECS` (default `10`, `0` disables idle trimming), and `DANGER_RATTLE_THREADS` (default up to `4`, `0` = all cores).
