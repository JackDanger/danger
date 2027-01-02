//! Short, command-specific help. These pages also work without Cargo, a
//! manifest, a cache directory, or access to the build host.

/// The language on one page: a model that `danger test` passes.
pub(crate) const LANGUAGE: &str = include_str!("language.dg");

/// `AGENTS.md` for a reader without the repository: its links lead to the web, and the paragraph for
/// those who change Danger itself is left out.
static AGENTS: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    let page = include_str!("../../../../AGENTS.md").trim_end();
    let kept: Vec<&str> = page.split("\n\n").filter(|p| !p.starts_with("**Changing Danger itself?**")).collect();
    kept.join("\n\n").replace("](docs/", "](https://github.com/JackDanger/danger/blob/main/docs/")
});

const OVERVIEW: &str = "Compile Rust, Go and Rattle programs and check concurrent Danger models.

Usage: danger [+TOOLCHAIN] <COMMAND> [OPTIONS]

Agents: run danger help agents, then danger help language.

Start here
  new             Create a Cargo project, a Rattle program (--rattle), or a .dg model (--model)
  demo            See two workers lose an update, with the failing schedule
  example         Browse bundled models or save one to edit
  doctor          Inspect the project and its compiler setup
  toolchain       Install or inspect the prebuilt Rattle + LLVM toolchain

Work on a project
  build, b        Compile a project with the optimized Danger-native LLVM backend
  fast            Compile incrementally with the fast Rattle dev backend
  run, r          Build and run a program, passing arguments after --
  check, c        Type-check Rust or model-check Go and .dg concurrency
  prove           Prove a .dg model for runs of every length and save the facts it needs
  test, t         Run Rust/Go tests or compare model results with expect lines
  plan            Check a closed executor and emit its effect DAGs
  audit           Break a .dg model on purpose and show what its claims miss
  emit            Write the Rust or Go (--go) generated from a .dg model
  cargo           Pass commands and options directly to Cargo

Verify and CI
  lint            Find bounds a .dg model wrote at its own small size, not its shape
  locks           List a model's lock order, check a host lock trace, or write its C++ header
  host            Write a model's cells, waits, stops, effects, tasks and jobs as C++ types
  trace           Check a host trace: refuse an event the model does not declare
  downstream      Run a project's gates with its pinned Danger and this one: the verdicts that changed
  opt-report      Show which checks were proved and elided vs kept, with hints
  coverage        Show which goals each kind of model reached, and fail on an empty cell
  sim             Sample a seeded schedule and shrink a failing trace
  replay          Check a trace recorded outside Danger against the model's functions
  digest          Print the semantic digest of a .dg file, which comments do not change
  lock            Pin workspace models and .proof files in danger.lock.json (--check in CI)
  certificate     Export or replay a Boolean Alethe or RUP proof
  z3              Run the built-in SMT solver on an SMT-LIB file
  verify-receipt  Check digests and replay embedded certificates
  validate-arm64  Check a linked AArch64 binary's atomics, barriers and W^X after linking
  validate-win64  Check a linked Windows x86-64 PE32+ binary's ABI, shadow space and W^X
  bisect          Binary-search git history to find the first commit that broke a proof or check

More tools
  fmt, clippy, doc, tree, add, clean and other common Cargo commands
  completions     Generate tab completion for your shell

Try it
  danger demo
  danger build --release
  danger check main.go
  danger example counter -o counter.dg
  danger check counter.dg --variant racy

Help topics
  danger help agents     How an agent uses Danger, and what each answer means
  danger help language   The .dg language on one page
  danger help backends   Compilers and their setup

Use danger help <COMMAND> for options.
Use danger --version to see the installed version and platform.";

const AUDIT: &str = "Break a .dg model on purpose and report each break no claim notices.

Usage: danger audit FILE.dg [OPTIONS]
       danger audit PACKAGE [OPTIONS]    Each .dg model of a Cargo package

Each break mirrors a real concurrency bug: an atomic update split in two,
a lock left out, two operations swapped, a missing store, wait or check,
a bound off by one, a condition the wrong way around, a case that does
nothing. A break that shows nothing the model does not is left out. For
the rest a claim of the model has to fail on a real run. STRONG speaks
of these breaks only, so write a `variant` for each other decision that
matters.

For each break that no claim notices, the report gives a run, the value
that differs and one line to add. The line was checked: the model keeps
it and the break does not.

  --variant NAME     Audit a variant (repeatable)
  --model NAME       Audit under another model block
  --max-states N     Search further before giving up on a break
  --memory-mb N      What the states may take (default: 1536 MB for the
                     original, 6144 MB with --max-states); a model with
                     large states reaches this bound before --max-states
  --protect-specs REF
                     Fail if claims, lemmas, expects or accepts were weakened
                     or removed relative to git REF
  --receipt FILE     Emit a tamper-evident verification proof receipt JSON
  --json             Print the same facts as one JSON object
  --brief            The same, cut to what is left to do
  --sarif            Emit SARIF 2.1.0 for code scanning
  -v, --verbose      Show build and run times
  --mutate f,g       Change one comparison, `&&`, `||`, boolean or number
                     of these functions at a time instead, and report each
                     mutant that no claim kills (--only PREFIX, --limit N,
                     --jobs N, --no-explore)
  --suggest          Emit proved `#[ensures(...)]` strengthening clauses
                     that rule out any `cheat_accepted` trivial bodies
  --refuse FILE      Persist rejected cheat bodies to FILE (JSON) and fail if
                     any previously refused cheat is still accepted

When a model declares `lemma`s, `danger audit` also runs lemma ablation
to report which lemmas are load-bearing and which are redundant. For
contracted functions with `#[ensures]`, `danger audit` also runs
precondition ablation, tautological-postcondition detection, and
adversarial cheat synthesis (`cheat_accepted`) to catch postconditions
that trivial constant or identity bodies satisfy.

Without --variant and --model it audits the first case that the file
expects to pass, with the values of `model audit { .. }` if the file
has that block. To keep a gap on purpose, write in the source:
  accept break_worker_drop_flag: \"the flag is only a hint\";

Exit codes: 0 every break is noticed or accepted, 1 the model itself
breaks a claim, 2 a gap or an undecided break is left, 3 the checker
refuses the model, 4 the input is not valid. See docs/audit.md.";

const PROVE: &str = "Prove a .dg model by induction and save the helper facts the proof needs.

Usage: danger prove FILE.dg [OPTIONS]
       danger prove FOLDER [--check] [--fresh] [--json | --brief]
       danger prove --compare LEFT RIGHT [--json | --brief]

A folder or package means every model in it, and each variant and spec that has
a saved proof. With --check it means every saved proof.

  --try 'FACT'     Try a fact (repeatable). It is proved or reported, never assumed.
  --variant NAME   Prove this variant (repeatable). Each selection has its own facts.
  --model NAME     Use a named parameter set
  --spec NAME      Prove the invariants of `spec NAME` by induction over its
                   actions. A file with specs and no process proves its only one
  --cases          Prove a spec case by case, as `split on` in an action asks.
                   A case that the solver gives up on is split by the words its branches test
  --no-split       With --cases, leave the cases that the solver gives up on unsplit
  --only CLAIM     Prove only this claim, or a built-in one such as panic.
                   The file's other claims are still assumed at both ends of
                   every step: the flag limits what is reported, not what is
                   assumed. A claim so proved is not recorded for --assume;
                   the record fills from the whole file's proof
  --timeout SECS   Give up after SECS seconds with an undecided verdict (exit 2)
                   that names the claims still open. DANGER_PROVE_TIMEOUT sets
                   it too. A proof still at work says so on stderr every 30 s
  --assume LEMMA   With --only, the lemmas to prove with it (repeatable)
  --check          Write nothing, and ask only whether the saved proof is current
  --certificate    With a .rs contract file, export (or with --check, verify)
                   a self-contained RUP certificate in FILE.rs.alethe
  --fresh          Ignore the saved facts and search again
  --gates          Run each `expect [V] => proved C` or `unproved C` whose model
                   and spec these options select, with exactly these options
                   and the expect's variants: a bug variant must stay unproved
  --verdict        Print one object with the verdict, and exit with its own code:
                   0 pass, 1 violated, 2 incomplete, 3 refused, 4 invalid,
                   5 gave up (the solver answered unknown), 6 spent the work limit
  --protect-specs REF
                   Fail if claims, lemmas, expects or accepts were weakened
                   or removed relative to git REF
  --receipt FILE   Emit a tamper-evident verification proof receipt JSON
  --compare L R    Compare two prove JSON reports, receipts, or .proof files
                   for matching sizes, arithmetic, and assumptions
  --json           Print one JSON object
  --brief          The same, cut to what is left to do
  --sarif          Emit SARIF 2.1.0 for code scanning

The facts go to FILE.proof beside the model, or FILE.SPEC.proof for a spec.
Commit it. danger check --prove proves them again from the program, so a wrong
fact never proves a false claim. A `lemma` in a spec is a helper invariant.

  danger prove lock.dg
  danger prove lock.dg --try 'next >= serving'
  danger prove . --check                          In CI

Exits 0 if every claim is settled, 1 if a real run breaks one, 2 if a claim
or fact is not proved or a proof holds only up to an overflow or panic, 3 if
the prover refuses the program and 4 if the input is not valid. With --check
it exits 0 if the file is current, and names each claim still open.";

const BUILD: &str = "Compile a project or a single file.

Usage: danger build [PATH] [OPTIONS]

PATH defaults to the current project. Pass a directory, Cargo.toml,
or a .rs, .rt or .dg file. Cargo builds keep the usual target directory.
Single-file builds print the path of the artifact. A .rs file builds
on its own. A standalone lib.rs or --lib builds a Rust library (.rlib).
Pass the project directory to include Cargo dependencies. A Rattle
directory uses src/main.rt first, then src/lib.rt. Use --lib to select
the library. Rattle library builds check the crate without linking.

Default compiler
  Cargo package          llvm. If Cargo.toml has [package.metadata.danger.rattle]
                         and a Rattle toolchain is set up, native, and llvm
                         with --release
  Virtual workspace, -p or a flag only Cargo knows
                         Cargo and rustc
  .rs or .dg file        rustc
  .rt file or directory  native, and native-o3 with --release
  Go module or .go file  go

Compilation modes
  -r, --release          Turn off overflow checks and debug assertions. It picks
                         another compiler only where the list above says so
      --fast             Use native, for quick incremental builds (alias:
                         danger fast). A .dg file still builds with rustc
      --native           Use native, or native-o3 with --release. Neither
                         needs LLVM. A .dg file still builds with rustc

Codegen backends  --codegen NAME  (alias: --backend NAME)
  native      Rattle's development compiler (legacy alias: `rattle`)
  native-o3   Rattle's optimizing compiler (legacy alias: `rattle-o3`)
  llvm        Danger MIR through LLVM -O3 + ThinLTO
  rustc       Your Cargo and rustc
  go          Your Go compiler (a .dg file builds via -overlay)

With [package.metadata.danger.rattle] in Cargo.toml, native, native-o3
and llvm use the port's features and local dependencies.

A panic ends the program, with no unwinding. For catch_unwind and a
thread's join to survive one as under Cargo, add this to Cargo.toml
(native, native-o3, and llvm all unwind; native C links use llvm).
A standalone .rs/.rt/.dg file can say #![panic(unwind)], which also
supports strict-barrier --verdict builds on native and native-o3.
  [package.metadata.danger]
  panic = \"unwind\"

Common options
  -r, --release              Enable release settings
      --contracts            With build --release, prove a path-only Cargo
                             workspace and compile its checked snapshot.
      --certified            With --contracts, require locked proofs (Boolean
                             Alethe or RUP) for all contracted files and run
                             no SMT solver.
  -o, --output PATH          Set the output file for a Danger build
  -w, --watch                Rebuild automatically on every file save (Rattle)
  -v, --verbose              Show build stages and timings
      --edition YEAR         Set the Rust edition of a .rs file (default 2021)
      --variant NAME         Select a .dg variant (repeatable)
      --target-cpu CPU       Select a CPU for rustc or LLVM

A .dg file's functions as a C library (no runtime, no libc)
      --functions            Build its pub fns into a freestanding object with
                             a C ABI, and OUT.h, a C header for it
      --emit obj|staticlib   Write a relocatable .o or a .a (default: by -o)
      --prefix P             Name each export P + fn (default: STEM_)
      --export F,G           Export these fns only (each must have a C form);
                             F=SYMBOL exports F as SYMBOL
      --panic trap|refuse    A panic traps (default), or the build fails if
                             any panic survives optimization
      --target ARCH          x86_64 or aarch64 Linux (aarch64: BTI and PAC)

Cargo projects
  -p, --package NAME         Select a workspace member
      --bin NAME             Build one executable
      --lib                  Build the library
      --libc musl            With --lib: link against musl instead of glibc
  -F, --features LIST        Enable package features
      --no-default-features  Disable default features
      --all-features         Enable all package features
      --locked               Require an up-to-date Cargo.lock
      --offline              Keep Cargo offline
      --frozen               Combine --locked and --offline
      --manifest-path PATH   Choose a Cargo.toml
  Ordinary Rust builds support all cargo build options, including
  --workspace, --locked, --offline, --target TRIPLE and --target-dir DIR.
  Run danger cargo build --help for all options in your Cargo version.
  --offline controls Cargo. Rattle still uses the configured build host.

Rattle and LLVM
      --rattle-deps          Include local libraries listed in BUILD.bazel
      --target ARCH          x86_64 or aarch64 (Rattle or LLVM), or
                             riscv64 (LLVM, without a verdict)
      --verdict              Require a safety verdict (--lib checks crates)
      --trust-deps           With --verdict, allow unproved dependencies
      --unproved             Explicitly skip the safety proof
      --prove                Prove each .dg invariant by induction first.
                             A release build may rely on what was proved.
  Local Rattle builds default to the host architecture. AArch64 needs a
  target-aware Rattle compiler and supports --unproved builds only.
  Standalone x86-64 release builds with these backends request proofs
  by default. Cargo needs --verdict. If any dependency is trusted, the
  root crate must prove but the executable has no whole-program verdict.
  See danger help backends for setup.

Examples
  danger +stable build --release --locked -p server
  danger build tool.rs -o bin/tool
  danger build src/main.rt --backend rattle
  danger build --backend llvm --target aarch64 --release";

const RUN: &str = "Build and run a program.

Usage: danger run [PATH] [OPTIONS] [-- PROGRAM_ARGS...]

In a Cargo project, use the same flags as cargo run. PATH can also be a
.rs, .dg or .rt file or a Rattle directory containing src/main.rt.
The first program argument starts the argument list, as with Cargo.
Use -- before flags or paths that look like source files or projects.

  -r, --release          Enable release settings. Without it, a .dg or .rs
                         file is optimized once it has run for a second
      --bin NAME         Select a Cargo executable
  -p, --package NAME     Select a workspace member
      --variant NAME     Select a Danger variant
      --backend NAME     rustc, rattle, rattle-o3 or llvm
      --target ARCH      x86_64 or aarch64 for Rattle or LLVM,
                         or riscv64 for LLVM
      --rattle-deps      Include local libraries listed in BUILD.bazel
      --on-host          Run on the configured Rattle build host without
                         downloading. Uses a temporary directory, no stdin.

  danger run --bin server serve --port 8080
  danger run hello.rs -- Alice
  danger run counter.dg --release
  danger run src/main.rt --on-host

See danger help build for build options. Rattle and LLVM produce Linux
executables. See danger help backends for running on another platform.";

const CHECK: &str = "Type-check Rust or explore the schedules of a concurrent program.

Usage: danger check [PATH] [OPTIONS] [-- EXPLORER_OPTIONS...]

  Rust          Run cargo check or type-check a standalone .rs file
  Go            Exhaustively check goroutines, channels, mutexes, WaitGroups & races
  Danger .dg    Explore one model locally, including its invariants
  Rattle .rt    Explore a program or type-check a library with Rattle
  Mixed Cargo   Explore the default case of every .dg model in src/
                Cargo-only options such as --locked select cargo check.
  Mixed Go      Check both .dg models and Go concurrency (use --go for Go only)

Model options
  --cargo           Force cargo check, even in a mixed project
  --go              Force Go checking, even in a mixed project
  --lib             Type-check a library (automatic for lib.rs and lib.rt)
  --edition YEAR    Rust edition of a standalone .rs file (default 2021)
  --variant NAME    Enable a declared variant (repeatable)
  --model NAME      Choose a named set of .dg model parameters
  --arch MODEL      Execution-graph model for MP/SB checks (rc11, x86_64 or aarch64)
  --optimize        Show orderings preserving the checked graph property
  --strict          Fail the check on formal analysis warnings
  --prove           Also prove claims by induction, for runs of every
                    length. A search still covers what is not proved.
  --spec NAME       Check a .dg specification on its own
  --only CLAIM      Judge only this declared claim (repeatable), besides
                    panics and deadlocks; the others are left out
  --module PATH     Select one model by path or unique short name
  --rattle-deps     Include local libraries listed in BUILD.bazel
  --explorer NAME   local (standalone .dg) or mir (Rattle toolchain)
  --fine            Explore smaller steps
  --max-states N    Optional state limit. By default explore until the search finishes.
                    A cutoff returns INCOMPLETE with no verdict.
  --quiet-mir       The MIR explorer's stderr beats (the elapsed time and the run's
                    state cap, every 10 s) are not wanted this run
  --no-liveness     Skip liveness checks for a model
  --no-symmetry     Explore every relabeling of interchangeable processes (local)
  --every-failure   Go on past the first broken claim, to --max-states or the
                    end, and report each claim that breaks (local)
  --strict-vacuity  A claim `!GUARD || CLAIM` whose guard no explored state
                    made true is undecided, not checked. Without it, check
                    names each such claim UNTRIGGERED and still passes (local)
  --gates           Run each `expect` whose model and spec these options select,
                    once, with exactly these options and the expect's variants,
                    and compare its answer with the verdict (also for prove)
  --verdict         Print one object with the verdict and exit with its own code:
                    0 pass, 1 violated, 2 incomplete, 3 refused, 4 invalid,
                    5 gave up, 6 work limit (also for prove and test)
  --allow-slow-storage
                    Go on when reading older states back from disk has
                    taken over a minute and most of the time. The
                    checker stops there otherwise.
  --checkpoint FILE Save a resumable checkpoint if exploration stops early
                    (--max-states, slow storage or disk limit)
  --resume FILE     Resume a saved local exploration checkpoint
  --shards N        Run N hash-partitioned safety-checking shards locally
  --shard K/M       Run shard K of M (requires --shard-dir DIR, M >= 2)
  --shard-dir DIR   Shared directory coordinating sharded BFS rounds
  --protect-specs REF
                    Fail if claims, lemmas, expects or accepts were weakened
                    or removed relative to git REF
  --receipt FILE    Emit a tamper-evident verification proof receipt JSON
  --json            Emit one result for a model, Cargo or standalone type check
  --brief           The same, cut to what is left to do
  --sarif           Emit SARIF 2.1.0 for code scanning
  -v, --verbose     Show compiler timings

A model check answers each claim by name: every invariant, transition,
property and refinement, and panic, overflow, deadlock and leak. An open
claim shows why and what to do next. A step where a proof is stuck may
never happen, so it is no bug.

Exit codes of check and test for models
  0  every claim is settled, or accepted in the source
  1  a claim is broken: the trace is a real run
  2  a claim is undecided
  3  the checker refuses the program
  4  the input or command line is not valid, or a tool is missing

For large local models, older state records spill to temporary storage
once memory runs short. DANGER_STATE_DIR chooses the directory.
DANGER_STATE_MEMORY_MB sets a fixed index and snapshot budget instead.
DANGER_STATE_DISK_MB caps scratch space in MiB; use 0 to stop before
spilling. Without it the cap is an eighth of the disk free at the first
spill, and reaching it gives INCOMPLETE: use a larger cap, or --shard K/M
on other machines. The N shards of --shards N share one cap.

The MIR explorer prints its report only when a run ends: a model that
draws many states keeps it minutes without a word on stdout (peterson.dg
went past 130,000 states in 5 minutes), so check names the wait on its
own on stderr every 10 s, with the run's state cap (`-- --max-states N`,
or none). `-- --max-states N` ends a run like that at the
bound with INCOMPLETE, instead of waiting it out. `--quiet-mir` stills
the beats.

Examples
  danger check --workspace --all-targets --json
  danger check lib.rs --json
  danger check --explorer mir --bin server --max-states 50000
  danger check counter.dg --variant racy
  danger check counter.dg --explorer mir -- --replay 0
  danger check src/main.rt -- --preemptions 2
  danger check --module work_queue --spec WorkAccounting
  danger check --module queue --explorer local

Without a configured Rattle host, each Cargo model runs locally in
isolation. Cargo targets, features and in-crate checks require MIR.
A unique --variant, --spec or --model selects its module automatically.

MIR --replay PICKS runs a single script. REPLAYED gives no search
verdict. Use --by-replay to explore all schedules by replaying choices.

Use danger check --message-format=json for Cargo’s message stream.
A Rust type check alone gives no concurrency verdict. Use danger test
to compare the results of several variants with their expect lines.";

const TEST: &str = "Run Rust tests or check the expected results of a model.

Usage: danger test [PATH] [OPTIONS] [-- TEST_OPTIONS...]

In mixed projects, Rust filters and Cargo-only flags select cargo test.
Use --module to request a specific model. A standalone .rs file
uses rustc --test. A .dg test checks every expect line. Finding a declared
violation counts as a successful test. Use danger check for its trace.
When an expect line has #[expect_local(VERDICT)], both local modes
require that exact verdict. MIR requires the verdict after =>.
For a named local violation, use #[expect_local(violates(NAME))].

Model options
  --cargo           Force cargo test, even in a mixed project
  --go              Force `go test` (with `.dg` overlay), even in a mixed project
  --list            Show expected verdicts and replay commands without
                    compiling or contacting a build host
  --quick           Skip expectations marked #[slow]
  --explorer NAME   local (standalone .dg) or mir (Rattle toolchain)
  --module PATH     Select a model in a Cargo project
  --fine            Use smaller steps in MIR. Local tests run both modes.
  --max-states N    Optional per-search state limit. No limit by default.
  --no-liveness     Skip liveness checks for a model
  --no-symmetry     Explore every relabeling of interchangeable processes (local)
  --allow-slow-storage
                    Go on when reading states back from disk takes most of the time
  --protect-specs REF
                    Fail if claims, lemmas, expects or accepts were weakened
                    or removed relative to git REF
  --receipt FILE    Emit a tamper-evident verification proof receipt JSON
  --json            Emit one JSON object with all results and counts
  --brief           The same, cut to the cases that do not match
  --sarif           Emit SARIF 2.1.0 for code scanning
  -v, --verbose     Show compiler and test timings

  danger test --workspace
  danger test my_test -- --nocapture
  danger test -- --list         List Rust tests
  danger test counter.dg --list --json
  danger test counter.dg
  danger test --module work_queue
  danger test --explorer local  Check self-contained .dg modules in src/";

const BACKENDS: &str = "Choose a compiler with danger build --backend NAME.

  rustc       Installed Cargo and rustc. Works on the host platform.
  go          Installed Go toolchain. Supports `go build -overlay` and GOOS/GOARCH.
  rattle      Native builds for Linux or Apple Silicon.
  rattle-o3   Rattle native builds with -O3.
  llvm        Rattle MIR through mir-llvm for x86-64 or ARM64 Linux.

The standard installer includes the CLI, checker runtime and examples.
Cargo uses your Rust toolchain. The local .dg checker needs no Rattle.

Rattle defaults to the local architecture or x86_64 for a remote host.
AArch64 needs a Rattle compiler with --target support. On macOS it emits
an Apple Silicon executable. On Linux it emits a Linux ARM64 executable.
Use --unproved for AArch64. Rattle proofs currently require x86_64.

Rattle setup (choose one)
  Prebuilt Danger Rattle + LLVM toolchain (macOS ARM64 or Linux x86-64)
    danger toolchain install
  Built checkout on Linux
    export RATTLE_SOURCES=/path/to/rattle
    export RATTLE=\"$RATTLE_SOURCES/build/rattle\"
  Prebuilt Danger toolchain with bin/rattle
    export DANGER_TOOLCHAIN=/path/to/toolchain
  Configured Linux host
    export DANGER_BUILD_HOST='ssh HOST bash -s'

Only use a host you trust. Builds send sources and, for Cargo, prepared
dependencies. The shell reads a script on stdin. Diagnostic output belongs
on stderr. A build host does not automatically run your executable.
For a remote Rattle build, use danger run --on-host to run it there.
To run a Linux binary locally with a wrapper, set DANGER_RUNNER to the
wrapper executable. It receives the binary path and program arguments.

A .rt file or a directory with src/main.rt or src/lib.rt selects Rattle.
When both are present, --lib selects src/lib.rt. Cargo.toml takes priority
in the same directory. Select a .rt file explicitly to use Rattle there.
With --rattle-deps, Danger also sends referenced sources of local
libraries declared in BUILD.bazel. It reads literal Rattle rules under
MODULE.bazel without running Bazel. Use Bazel for dynamic targets or
multi-crate proofs. Release x86-64 builds need explicit --unproved here.

A bare danger build of a Cargo package uses llvm, and danger run and
danger test use rustc. The Rattle and LLVM backends support a subset of
Rust. Upstream Rattle can run MIR checks on .rt and supported Rust.
For .dg through MIR or mixed Cargo builds, use the Danger fork.
LLVM also needs mir-llvm, clang-19 and lld. On Debian or Ubuntu run
sudo apt install clang-19 lld-19 llvm-19. Proofs require a matching kit.

Use danger doctor for local paths or danger doctor --probe to contact
the configured host without sending project files. See danger help build
for proof flags.";

pub(super) fn page(name: &str) -> Option<&'static str> {
    Some(match name {
        "" | "help" => OVERVIEW,
        "new" => "Create a Rust or Rattle project, or add a standalone .dg model.

Usage: danger new [OPTIONS] PATH

  --rattle        Use Rattle instead of Cargo
  --model [NAME]  Create NAME.dg, a standalone concurrency model (default:
                  handoff). Name a folder after it to create it there
  --lib           Create a library (src/lib.rs or src/lib.rt)
  --bin           Create an application (src/main.rs or src/main.rt, default)

Rust projects accept all cargo new options. Use danger init for an
existing directory. See danger help backends for Rattle setup.

  danger new my-app
  danger new --lib my-library
  danger new --rattle my-worker
  danger new --rattle --lib my-library
  danger new --model handoff",
        "init" => "Start a project or add a concurrency model in an existing directory.

Usage: danger init [OPTIONS] [PATH]

The default is cargo init in the current directory. Add --rattle to
create src/main.rt or --rattle --lib to create src/lib.rt. Add --model
[NAME] inside any Cargo project to create a self-contained src/NAME.dg
model that runs locally without Rattle. Danger keeps existing files intact.

  danger init --lib
  danger init --rattle
  danger init --model handoff",
        "cargo" => "Pass arguments directly to your installed Cargo.

Usage: danger cargo <COMMAND> [OPTIONS]

Use Cargo plugins, aliases and workspace commands with their usual
arguments. This form skips model discovery and Danger option parsing.

  danger cargo build --help
  danger cargo test --workspace -- --ignored
  danger +nightly cargo rustc -- --emit=mir

Common Cargo commands also work directly, including add, bench,
clean, clippy, doc, fetch, fix, fmt, init, metadata, new, remove,
rustc, tree and update. Use danger help build for compiler selection.",
        "build" => BUILD,
        "fast" => "Compile incrementally using Danger's fast native development compiler.\n\nUsage: danger fast [PATH] [OPTIONS]\n\nEquivalent to `danger build --fast [PATH] [OPTIONS]` (alias for `--codegen native`).\nSupports the same options as `danger build`, including --watch, --lib, and --bin.\nUse `danger build --release --codegen llvm` for maximum shipping speed.\n\nA fast build that runs on rustc says why on stderr, with what turns on the\nRattle dev backend (`--backend rattle`, an installed toolchain): run\ndanger doctor for the setup.",
        "run" => RUN,
        "check" => CHECK,
        "prove" => PROVE,
        "test" => TEST,
        "audit" => AUDIT,
        "sim" => "Sample seeded schedules of the local checker and shrink the first safety failure.

Usage: danger sim FILE.dg [--seed N] [--seeds COUNT] [--steps N] [--fine] [--model M]
       [--spec S] [--variant V].. [--fault STEP:PROCESS[=INDICES]].. [--write-trace FILE]

Start at seed 0 by default. --seeds COUNT tries consecutive seeds until
the first safety failure. Each walk starts from scratch with up to 1000 steps.
--fault 2:byzantine=0 pins a zero-based choice index. Supply all indices
with commas for steps with several choices. A fault reserves a process
or spec action from the ordinary schedule and requests one step of it at
the given position, counting from 1. A blocked injection ends the run.
Repeat the same arguments and seed to reproduce the original walk.

Exit 1 means a sampled safety failure. Exit 2 is inconclusive, including
when the walk finishes. Simulation does not check liveness or deadlock.
--write-trace creates a new file for danger check FILE.dg --trace FILE.
It records the reduced failure or the last walk when all are inconclusive.
Use the same --fine, --model, --spec and --variant options for replay.",
        "replay" => "Check a trace that an adapter recorded against the model's functions and spec.\n\nUsage: danger replay FILE.dg --trace TRACE.jsonl [--write [OUT.jsonl]] [--spec S] [--project FN] [--model M] [--variant V].. [--json]\n\nEach line of TRACE is one JSON object, in the model's words (or concrete\nsnapshots when the file declares `project S(raw: Type) { .. }` or you pass\n`--project FN`, including explicit `concrete_before` / `concrete_after`):\n\n  {\"call\": \"ex_multi\", \"args\": [[1, 2], [0], 3], \"result\": [1, 2]}\n  {\"action\": \"answer\", \"args\": [2], \"before\": {\"sent\": 0}, \"after\": {\"sent\": 1}}\n\nA call runs a function of the program and compares `result`. An action of\nthe spec (--spec) first sets the variables `before` names, the others keep\ntheir values from the steps before (from the spec's first state), checks\nthat each argument is in its domain and the guard holds, runs it, and\ncompares the variables `after` names. An object compares only the fields it\nnames; a number may be written as a \"0x..\" string. A panic at a step is a\ndivergence too.\n\nWith --write, any step that omits `result` or `after` (or an unambiguous\neffect output) is filled in with what the model produced. Without a path,\n--write updates a single --trace file in place; pass --write OUT.jsonl to\nwrite to another path (or for multiple traces). Nothing is written if any\nstep diverges, panics or is invalid.\n\nIt exits 0 when every step agrees, 1 at the first that does not, naming the\nline, the step and the first word that differs, and 4 for a line it cannot\nread. The functions are compiled with rustc as `danger emit --functions`\nwrites them, every variant false unless --variant names it, and the params\nas the `model` block --model names sets them (the unnamed block without it),\nas `danger check` does. A counterexample of `danger check` with\nDANGER_TRACE_JSONL=PATH set is written to PATH in this form.\n\n  danger replay env.dg --trace port.jsonl\n  danger replay env.dg --trace calls.jsonl --write golden.jsonl\n  danger replay protocol.dg --spec Keeper --project snap_to_model --trace raw.jsonl --json",
        "digest" => "Print the digests of .dg files: one of what they say, one of their bytes.\n\nUsage: danger digest FILE.dg.. [--json]\n\nThe semantic digest is the SHA-256 of the file's tokens, with the items its\n`use` lines take from other files, so comments, blank lines and indentation\ndo not change it. Key gate results by it, so that a comment-only edit to a\npinned file keeps them; the second line of each file that `danger emit\n--functions` or `--records` writes carries it too.\n\n  danger digest protocol.dg\n\nPer claim: danger digest FILE.dg (--claim NAME.. | --claims) [--spec S]\n  [--model M] [--variant V].. [--prove] [--units] [--json] [-- OPTIONS]\n\nprints the digest of what a check (with --prove, a proof) of each claim can\nread: the claim, the spec's state, init and every action, the model's params\nand constraints, the variants, every item these name transitively, the\nOPTIONS of the run after --, and the danger binary. An edit to an item the\nclaim does not reach, to another claim or to a comment leaves it. --claims\nprints every claim and @run (the whole run). --units lists the slice.\n\nAfter `danger check FILE.dg .. --explorer local --record-calls SIDECAR` (or\n`danger prove FILE.dg .. --record-calls SIDECAR`):\n  danger digest --carry SIDECAR [FILE.dg] [--from OLD.dg] [--claim NAME]..\n  [--units] [--json]\nexits 0 when no function that run called, and nothing else in the\nclaims' slices, changed: the answer still stands. 1: run again. Branches\nthat the model's params, variants and dispatch words never take are left out.\n--from OLD.dg, the file the run read, carries a sidecar of an earlier Danger.\n\n  danger digest ne.dg --spec Engine --model merge0 --claims -- --max-states 2000000",
        "lock" => "Generate or verify a tamper-evident workspace proof lockfile (danger.lock.json).\n\nUsage: danger lock [FOLDER] [--check | --embed] [--output FILE] [--json]\n\nScans FOLDER (default: .) for every .dg model, contracted .rs file, and .proof\nfile, recording each file's SHA-256 digest, paired .proof SHA-256, solver\nversion, static AnTT audit cleanliness (0 axioms / 0 proof holes), claim\ncount, and overall lock_sha256 under schema `danger-proof-lock/v1`.\n\n  --embed          Include checked Alethe certificates for offline replay.\n  --check          Verify an existing lockfile against the workspace without\n                   writing. Exits 0 if every file and lock_sha256 matches,\n                   or 2 listing exact drifted, missing, or added files.\n  --output FILE    Path to danger.lock.json (default: FOLDER/danger.lock.json)\n  --json           Print the lockfile or check result as JSON\n\n  danger lock examples\n  danger lock examples --check",
        "certificate" => "Usage: danger certificate FILE.smt2|FILE.rs [--export own|CVC5] [--receipt FILE]\n\nCheck FILE.alethe without a solver, or export it first.\nUse --export own for self-contained RUP certificates covering bitvector and\narray SMT obligations, or --export CVC5 for Boolean Alethe proofs. See docs/cli.md.",
        "z3" => "Run Danger's built-in SMT solver on SMT-LIB 2 files.

Usage: danger z3 FILE.smt2.. [-model] [rlimit=N]
       danger z3 -in [-model] [rlimit=N]

Prints the answer to each command in the files, such as sat, unsat or unknown.
The solver is part of danger and has the option names of Microsoft's Z3.

  -in         Read the script from stdin, as does a run with no file
  -model      Print a model after a last answer of sat
  rlimit=N    Stop each check after N units of work

  danger z3 query.smt2",
        "verify-receipt" => "Usage: danger verify-receipt FILE [INPUT]\n\nCheck the self-digest and input digest, then replay any embedded Boolean Alethe\nor RUP certificate. Ordinary receipts have no embedded derivation. They do not\nauthenticate the producer.",
        "validate-arm64" => "Check a linked AArch64 executable (Mach-O or ELF64) after linking.\n\nUsage: danger validate-arm64 BINARY [OPTIONS]\n\nDecodes the executable text and fails on a relaxed read-modify-write, a trap\n(BRK, HLT), a system register other than TPIDR_EL0, an indirect BR without a\nlocal jump table, a writable executable segment, or an entry point outside the\ntext. AArch64 --verdict builds run the same checks.\n\n  --relink BINARY2          Require byte-identical text from a second link\n  --mir-expectations FILE   Compare each symbol with an LLVM IR (.ll) or JSON file\n  --strict-symbol SUBSTR    Forbid plain LDR/STR and erased barriers in these symbols\n  --expect-text-sha256 HEX  Require this digest of the executable text\n  --require-dmb-ish         Require at least one DMB ISH or DMB SY\n  --require-svc             Require at least one SVC\n  --weak                    Allow relaxed read-modify-writes\n  --allow-rattle-runtime    Allow checked freestanding Rattle runtime FPCR and abort BRK sites\n  --allow-traps             Allow BRK and HLT\n  --allow-indirect-br       Allow indirect BR without a jump table\n  --receipt FILE            Write a proof receipt\n  --json                    Print the result as JSON (danger-arm64-validate/v1)\n\n  danger validate-arm64 target/release/app --json",
        "validate-win64" => "Check a linked Windows x86-64 PE32+ executable after linking (proofs/src/Win64Model.antt).\n\nUsage: danger validate-win64 BINARY.exe [OPTIONS]\n\nParses PE32+ headers (IMAGE_FILE_MACHINE_AMD64, 0x020b) and executable `.text`,\nenforces W^X section characteristics and entry point inside `.text`, verifies\n32-byte Win64 shadow space and 16-byte stack alignment before every `call`,\nchecks balanced `push`/`pop` of Win64 non-volatile GPRs (rbx, rbp, rdi, rsi,\nr12..r15), counts `lock`-prefixed atomics and `mfence`, and forbids `ud2`/`int3`\ntraps unless --allow-traps is passed.\n\n  --allow-traps             Allow `ud2` and `int3` trap instructions\n  --require-mfence-or-lock  Require at least one `mfence` or `lock` atomic\n  --expect-text-sha256 HEX  Require this digest of the executable `.text`\n  --json                    Print the result as JSON (danger-win64-validate/v1)\n\n  danger validate-win64 target/release/app.exe --json",
        "bisect" => "Binary-search git history to find the first commit where a check or proof broke.\n\nUsage: danger bisect <GOOD-REF> <FILE> [--prove | --check] [OPTIONS]\n\nSearches `git rev-list <GOOD-REF>..HEAD` by extracting each candidate commit's\nfile (and companion .proof file in --prove mode) into a temporary directory via\n`git show <sha>:<rel-path>` without modifying the working tree.\n\nDistinguishes actual check/proof failures (exit 1, 2, 3) from transient or\ntooling errors (exit 4, missing file), skipping transient commits instead of\nfalsely blaming them.\n\n  --check          Run `danger check` at each commit (default)\n  --prove          Run `danger prove` at each commit\n  --bad REF        Upper bound commit (default: HEAD)\n  --variant NAME   Pass --variant NAME to each run (repeatable)\n  --model NAME     Pass --model NAME to each run\n  --spec NAME      Pass --spec NAME to each run\n  --json           Print the bisect result and step history as JSON\n\n  danger bisect v0.1.0 examples/counter.dg --check\n  danger bisect HEAD~10 examples/peterson.dg --prove --json",
        "coverage" => "Fill a matrix of `cover` goals from checks of several models, and fail on an empty cell.\n\nUsage: danger coverage FILE.dg --jobs JOBS [--results DIR] [--fresh] [OPTIONS]\n       danger coverage FILE.dg --results DIR [OPTIONS]\n\nOptions: --coverage NAME, --spec S, --variant V, --json, and after `--` the\noptions of each check (--max-states N, --no-liveness, ..).\n\nA `cover NAME: EXPR;` is a state some run should reach; `danger check` prints\nCOVERED or UNCOVERED for each, and `covered` in its JSON. One state is enough,\nso a check that stopped early still shows what it reached.\n\n  cover run[p in 1..23]: bit(w[XL + 11], 32 + p);\n  cover flt[p in 1..23]: bit(w[XL + 29], 32 + p);\n  coverage faults for p in 1..23 {\n      column \"0 faults\": run[p] when FAULTS == 0;\n      column \"1 fault\": flt[p] when FAULTS >= 1;\n      names \"insert\", \"cover (merge)\", \"sync\";\n      optional p in [9, 10] because \"not in the first release\";\n      optional \"0 faults\" p in [7, 8] because \"only after a session loss\";\n  }\n\nEach line of JOBS is `MODEL` or `FILE MODEL` (FILE relative to JOBS; `default`\nis the model without a name). Each job is checked, and with --results DIR its\nJSON is kept there as STEM@MODEL.json and read again unless --fresh. With\n--results alone, every *.json of DIR is read. A cell (p, column) holds each\nmodel whose `model` values make the column's `when` true and whose check\nreached GOAL[p]. It prints the matrix as Markdown and exits 1 when a cell\nthat is not `optional` is empty, or a job gave no answer.\n\n  danger coverage model.dg --jobs jobs.local --results res --spec Engine\n\nRequirements: danger coverage --requirements REQUIREMENTS.md FILE.dg.. [--results DIR]\n\n`covers \"R-C3\"` after a claim's name links it to a requirement id of a Markdown\nfile (the first cell of a table row, or the first word of a heading or list item).\nThis runs `danger test FILE --json` for each file, lists each requirement with its\nclaims, their verdicts and the variants that break them, and exits 1 for a\nrequirement with no claim, or with none that a variant breaks.\n\n  invariant own_view covers \"R-C6\": ..;\n  danger coverage --requirements docs/REQUIREMENTS.md model.dg --results res",
        "downstream" => "Run a downstream project's gate command with its pinned Danger and with this one,\nand report each danger run whose verdict changed.\n\nUsage: danger downstream DIR --gates CMD [--pinned BIN] [--local BIN] [--json]\n\n  --gates CMD    The gate command, run with `sh -c` in DIR\n  --pinned BIN   The downstream's pinned danger (default: the first other danger on PATH)\n  --local BIN    The danger to try (default: this one; build the tree once first)\n  --json         One JSON answer on stdout; the gates' output goes to stderr\n\nEach side puts a danger of its own first on PATH, and names it in DANGER: it\nruns the side's binary with the same input and output, and notes the run's\ndirectory, arguments, exit code and `outcome`. So the gate command needs no\nchange. A run of one side is matched to the other's by directory and\narguments, the gate command's own exit code too. Each changed verdict is\nWORSE (passed with the pinned danger, not with this one), BETTER, or CHANGED.\nIt exits 1 when any is WORSE, else 0.\n\n  cargo build --release -p dangerc\n  target/release/danger downstream ../engine --gates 'python3 tools/gates.py' --pinned ~/pin/danger",
        "trace" => "Check a host's trace against what its model declares.\n\nUsage: danger trace check FILE.dg TRACE.jsonl [--json]\n\nEach line is one event. Lock and effect events are replayed as `danger locks\n--trace` replays them (the lock order, a blocking effect under a lock), and an\neffect's begin gives its arguments as the model declares them, as the\nemitted danger::host::effect::E<Host> records them:\n\n  {\"thread\": 7, \"op\": \"begin\", \"effect\": \"s3_put\", \"args\": [3]}\n  {\"thread\": 7, \"op\": \"end\", \"effect\": \"s3_put\"}\n  {\"thread\": 7, \"op\": \"acquire\", \"lock\": \"state_mutex\"}\n  {\"thread\": 7, \"op\": \"transition\", \"name\": \"drop_state.tomb\"}\n  {\"thread\": 7, \"op\": \"woke\", \"name\": \"sync_state.progressed\", \"how\": \"stopped\"}\n\nThe ops of danger host's types name one of the model's: transition and\nrefused a transition (CELL.T); wait and woke a wait (CELL.W) or its cell;\nnotify a cell; activate, schedule and deactivate a task; job_start and\njob_end a job; anchor_release an anchor; stop a stop. It exits 0 when every\nevent names what the model declares and keeps the rules, 1 at the first that\ndoes not (rule `undeclared` for an effect, lock, argument, op or name the\nmodel does not have), and 4 for a line that is not an event.\n\n  danger trace check host.dg build/smt-trace.jsonl",
        "host" => "Write a model's cells, anchors, stops, effects, tasks and jobs as a C++ header, so a\nhost changes its protocol state only through the model's transitions and\nperforms an effect only with its trace event.\n\nUsage: danger host FILE.dg --header OUT.h [--locks-include \"PATH/HostLocks.h\"]\n\n  cell drop_state { var tombed: bool = false; transition tomb() when !tombed { tombed = true; } }\n  cell sync_state guarded by state_mutex { var gen: u64 = 0;\n      transition synced() notifies all { gen = gen + 1; } wait progressed(seen: u64) until gen != seen; }\n  anchor parts;   task merge_task on pool captures parts { .. }   release parts;\n\nEach cell is danger::host::cell::NAME<Host> (NAME<Host, Mutex> when guarded):\none atomic word with compare-and-swap transitions when its vars fit 64 bits,\nelse a struct under a leaf mutex. A getter per var, snapshot(), T(args),\nwhich calls Host::refused(Transition) and aborts when the guard is false, and\ntry_T(args) -> bool. A guarded cell's members take the mutex the caller holds\n(Clang's -Wthread-safety checks it), notify its condition variable, and wait\nfor the model's predicates: wait_W(held, args), wait_W_until(held, deadline,\nargs). Its mutex type is the one `danger locks --header --guards` writes, so a\nguarded cell needs --locks-include. Anchored<Anchor::A, Host>, Task<Work::T,\nHost, Holder> and Job<Work::J, Host> check that no task or job outlives what\nit captures: Host::outlived(Anchor, user), then abort (docs/host-emit.md).\n\n  stop killed;   wait progressed(seen: u64) until gen != seen unless killed, shutdown;\n\nStopSource<Stop::S, Host> is a stop: stop() ends every wait `unless S`, now\nand later, and such a wait is [[nodiscard]] bool (false: stopped, or past its\ndeadline). An atomic cell's waits are woken by its `notifies` transitions. The\nhooks Host::waiting, woke, notified and stopped, when declared, trace them.\n\n  effect s3_put(key: u64) by S3.put blocking;\n\ndanger::host::effect::s3_put<Host>(perform, key) records Host::begin(Effect,\nargs, count), calls perform(const Performing<Effect::s3_put> &, key), which\nonly it can make, and records Host::end(Effect) as it returns or throws; a\nblocking one asks the locks header first. `danger trace check` reads the trace.\n\n  danger locks host.dg --header HostLocks.h --guards\n  danger host host.dg --header HostCells.h --locks-include HostLocks.h",
        "locks" => "List a model's locks and their rules, check a host's lock trace against them, or\nwrite the C++ header that carries them into a host build.\n\nUsage: danger locks FILE.dg [--plan EXECUTOR.dg] [--trace TRACE.jsonl] [--header OUT.h | --header -] [--guards] [--json]\n\nThe rules are the ones `danger check` holds a model to at compile time:\n\n  shared m: Mutex<T> level 5 = ..;          a nested lock has a strictly lower level\n  shared ps: [Mutex<T>; N] level 4 = ..;    one element held at a time\n  shared ps: [Mutex<T>; N] level 4 ascending = ..;   elements nest by rising index\n  shared lanes: Semaphore level 3 = 16;     acquire lanes { .. } holds a unit\n  effect put(k: u64) by S3.put blocking;    no leveled lock is held across it ..\n  shared merge: Mutex<()> level 9 held across put \"why\" = ();   .. unless it says so\n  #[host(\"part->mutex\")]                    the C++ name of a lock, for the header\n  #[host(class = \"Replica\", name = \"m\")]    the member `m` of class Replica\n  effect put(k: u64) by S3.put blocking for 3;   a call takes up to 3 ticks\n  shared m: Mutex<()> level 9 held across sleep \"why\" = ();   time may pass under it\n\nWith no option it lists the locks, the blocking effects, every nesting the\nprocesses write, and each use of a `held across` exception. For a semaphore\nit gives the most units its users can hold at once (`demand`), and whether that\nis above the capacity (`contended`: then a user waits).\n\n--plan adds the statements of a plan executor whose `share lane .. semaphore(NAME)`\nnames one of the model's semaphores: they may hold its whole capacity.\n\n--trace replays a host's lock events, one JSON object per line:\n\n  {\"thread\": 7, \"op\": \"acquire\", \"lock\": \"merge\"}\n  {\"thread\": 7, \"op\": \"acquire\", \"lock\": \"ps\", \"index\": 3}\n  {\"thread\": 7, \"op\": \"acquire\", \"lock\": \"lanes\", \"n\": 1}\n  {\"thread\": 7, \"op\": \"acquire\", \"lock\": \"ps\", \"index\": 1, \"try\": true}\n  {\"thread\": 7, \"op\": \"begin\", \"effect\": \"put\"}\n  {\"thread\": 7, \"op\": \"end\", \"effect\": \"put\"}\n  {\"thread\": 7, \"op\": \"release\", \"lock\": \"ps\", \"index\": 3}\n\n`lock` is the model's name or its #[host] name. A `try` acquire never waits,\nso it is held but in no order. It exits 0 when every event keeps the rules, 1\nat the first that breaks one (its line, the rule, and what its thread held,\neach with the line that took it), and 4 for a line that names no lock or\neffect of the model.\n\n--header writes DANGER_LOCK_ORDER_<lock> (Clang's acquired_after, checked\nwith -Wthread-safety-beta), DANGER_EXCLUDES_<effect> (locks_excluded on the\nfunction that performs a blocking effect), DANGER_BLOCKING_EFFECTS(X),\nDANGER_HELD_ACROSS_<lock>(X), and the lock and effect names a trace writes.\nOnly a scalar leveled mutex has an attribute; arrays and semaphores are checked\nby --trace. A lock with #[host(class = ..)] is ordered against its own class's\nmembers by DANGER_LOCK_ORDER_<lock>, against another class's by\nDANGER_LOCK_AFTER_<lock>_<Class> and DANGER_LOCK_BEFORE_<lock>_<Class>\n(qualified names: put them on the class declared later), and excluded by\nDANGER_EXCLUDES_<effect>_IN_<Class>. danger::locks::may_take(held, taken) is the\norder at run time. The compiler's own locks (__host) are left out.\n\n--guards (with --header) adds each scalar mutex as a C++ type:\ndanger::locks::Mutex<L, Host> refuses, before it waits, a lock out of the\nmodel's order under the locks its thread holds through the header, and\ndanger::locks::Blocking<E, Host> a blocking effect under one not held across\nit. DANGER_MUTEX_<lock>(Host) declares the member the model names;\ndanger::locks::Guard holds one where Clang sees it. Host says what a refusal\ndoes and what the lock trace writes (docs/host.md).\n\n  danger locks host.dg --trace build/locks.jsonl\n  danger locks host.dg --header src/Storages/DangerLocks.h",
        "lint" => "Find the bounds a model wrote at its own small size instead of naming its shape.\n\nUsage: danger lint FILE.dg [--prod SHAPE.dg] [--only FILE.dg].. [--json]\n\nA model runs at a small shape and production at a large one. A literal that\nhappens to equal the model's size passes every check and is wrong in\nproduction. Declare the shape:\n\n  shape NR: u64 = 3 prod 64;   // a const NR = 3 that production makes 64\n\nor give a file of the same constants with production values (--prod), and\nthe lint reports, in every function a model does not run:\n\n  literal-bound      a range's end, a count or a comparison (<, <=, >, >=, the\n                     literal on either side) that is a literal (or a constant\n                     that is no shape) equal to a shape, or a shape - 1\n  literal-cap        a counter or index of a loop over a shape that production\n                     grows, capped (< N, >= N, == N) or wrapped (& N-1, % N) below production\n  masked-accumulator a state word or parameter incremented and masked/wrapped\n                     below the largest production shape\n  literal-handle     a literal equal to a shape or shape - 1 passed as a call\n                     argument or stored directly into a state slot\n  sentinel           a bound that starts at MAX, is lowered only under a\n                     condition, then bounds a comparison: a failed read leaves it\n                     MAX, and the bound admits everything\n  status-fold        comparing a `codes` record field with `!=` or an ordering\n                     operator against one code folds the other codes together\n\nA value that only looks like a size (a retry cap, a code) is marked so:\n\n  #[not_shape] const MAXA: u64 = 8;   // no bound that reads MAXA is a finding\n  if status >= 7 { .. }  // not_shape   (no bound on this line is)\n  #[not_shape] fn env_step() { .. }  // skipped by danger lint\n\nPass --only protocol.dg to lint only functions declared in that file.\n\nThe lint counts the sites the marks suppress, and warns of a mark that\nsuppresses nothing.\n\nIt exits 1 on any finding. It follows array lengths declared with a shape\n(including type aliases, struct fields, parameters and locals) to name the\nshape an index or loop belongs to, and leaves out shapes of 64 or more only\nwhen no array type ties them. It cannot see what a value means: that an error\nstatus reads as absence.\n\n  danger lint protocol.dg --prod shape_prod.dg",
        "opt-report" => "Show which runtime checks and LLVM optimization facts were proved and elided vs kept.\n\nUsage: danger opt-report FILE.{rs,dg} [--json] [--brief] [--pfacts FILE] [--strict]\n\nVerifies contracts in FILE and reports, per function and line, every arithmetic\noverflow check, array/slice bounds check, guarded unwrap, unreachable trap,\nparameter/return value range, loop unroll bound, pointer aliasing (`noalias` /\n`inbounds`) site, and `SeqCst` atomic ordering that Danger proved and elided vs\nkept — together with concrete hints for unlocking each remaining optimization.\n\n  --pfacts FILE    Also inspect an existing .pfacts file (format 1 or format 2)\n  --strict         Exit 1 if any optimization site is kept (for hot-kernel CI gates)\n  --json           Emit machine-readable JSON (`danger-opt-report/v1`)\n  --brief          Emit a compact single-line agent summary JSON\n\n  danger opt-report src/kernel.rs\n  danger opt-report src/kernel.rs --brief\n  danger opt-report src/kernel.rs --strict --json",
        "plan" => crate::plan::HELP,
        "backends" => BACKENDS,
        "language" | "syntax" => LANGUAGE.trim_end(),
        "agents" | "agent" => &AGENTS,
        "demo" => "See a lost update in the bundled counter model.\n\nUsage: danger demo [--trace | --source]\n\n  --trace    Show the complete failing schedule\n  --source   Print the exact .dg source without compiling it\n\nThe demo succeeds when the atomic variant passes and the racy one fails.",
        "example" => "Browse bundled Danger models or save one to edit.\n\nUsage: danger example [NAME] [--path | -o FILE]\n\n  danger example                       List models\n  danger example counter               Print the source\n  danger example counter --path        Print the installed source path\n  danger example counter -o count.dg   Create a new file without overwriting\n  danger test count.dg                 Check all its expectations",
        "doctor" => "Inspect the current project and toolchain.\n\nUsage: danger doctor [--backend NAME] [--probe] [--json]\n\nChecks the runtime and tools for the current project. Rattle projects\nrequire Rattle. For Cargo, use --backend rattle to require that compiler\nor --backend rustc for Rust. By default this checks\nlocal configuration only. Add --probe to contact the Rattle host and\ncheck the compiler, libraries and optional tools without sending source.",
        "emit" => "Write the native Rust or Go (--go) program and model checker.\n\nUsage: danger emit FILE.dg [--go] [--model NAME] [--variant NAME] [-o PATH]\n       danger emit FILE.dg --functions [-o PATH]\n       danger emit FILE.dg --functions --tests cpp|rust [--prefix P] [-o PATH]\n       danger emit FILE.dg --records rust|cpp [--namespace NAME] [-o PATH]\n       danger emit FILE.dg --abi rust|cpp [--namespace NAME] [--prod SHAPE.dg] [--enum PREFIX].. [-o PATH]\n       danger emit FILE.dg --functions|--records L|--abi L [..] --check FILE\n\nPrints the generated crate directory (Rust) or .go file path (--go).\nDANGER_TARGET_DIR selects the cache root.\n\n--functions writes one Rust file with the program's params, variants (as\nCargo features), constants, types and functions, and no runtime, process or\nderive the source does not write, for a crate that calls the decisions the\nprover checked. A function only a model can run (choose, log!) is left out.\nIt prints the file to stdout, or writes it to -o PATH.\n\n--records writes the layout of every `record` in the file, as Rust or as a C++\nheader: constants, pack, unpack, and a getter and a setter for each field.\n\n--abi writes all that code outside Danger must agree on in one file: the codes\n(with an enum class in C++), every integer const and param with its value, the\nconstants a `shape` changes in a `model` and a `prod` namespace (--prod FILE\ngives other production values), the names of the procs and functions, and\nthe records. Pass --enum PREFIX (repeatable) to group `PREFIX_*` integer\nconstants into a codes family (`enum class`, `_known`, and `_name`). A constant\nit cannot work out is named in a comment.\n\n--check FILE writes nothing: it exits 0 when FILE is what the emit would write,\nand 1 naming the first line that differs. The stamp counts, so a file that\nanother danger build wrote is stale.\n\nThe second line of each such file names the danger binary and the input by\nSHA-256, and `danger emit` writes the same to danger-stamp.txt in the crate.\n\n  danger emit counter.dg\n  danger emit --go handoff.dg\n  danger emit steps.dg --functions -o src/steps.rs\n  danger emit protocol.dg --records cpp -o layout.h\n  danger emit protocol.dg --abi cpp --prod shape_prod.dg -o abi.h",
        "completions" => r#"Print a shell completion script. This command leaves your profile unchanged.

Usage: danger completions <bash|zsh|fish|powershell>

Enable for the current shell
  Bash          source <(danger completions bash)
  Zsh           autoload -Uz compinit && compinit
                source <(danger completions zsh)
  Fish          danger completions fish | source
  PowerShell    danger completions powershell | Out-String | Invoke-Expression

Homebrew installs Bash, Zsh and Fish completions with the formula."#,
        "version" => "Usage: danger --version\n\nPrint the installed release and platform.",
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn every_listed_command_lines_up_and_has_a_page() {
        let groups = ["Start here", "Work on a project", "Verify and CI", "More tools"];
        let mut in_group = false;
        for line in super::OVERVIEW.lines() {
            if groups.contains(&line) {
                in_group = true;
                continue;
            }
            if line.is_empty() || !line.starts_with("  ") {
                in_group = line.is_empty() && in_group;
                continue;
            }
            if !in_group || line.starts_with("  fmt,") {
                continue;
            }
            let names = &line[2..18];
            assert!(line.as_bytes()[18] != b' ' && names.ends_with(' '), "the description is out of line: {line:?}");
            for name in names.trim().split(", ").map(super::super::projects::alias).filter(|n| *n != "toolchain") {
                assert!(super::page(name).is_some(), "`danger help {name}` has no page");
            }
        }
    }
}
