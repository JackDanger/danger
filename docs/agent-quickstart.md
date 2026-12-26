# Agent Quickstart: Using Danger with Claude Code & Codex

In a Rust checkout, run `danger` to see the available checks. A bare `danger check` type-checks Rust when no models are present. With models under `src/` it explores their default cases. Use `danger test --json` to compare declared expectations, including fault cases.

## What works out of the box (macOS, Linux, Windows)

- **Local model checker (`danger check` / `danger test --json`):** Explores the bounded schedules of each self-contained `.dg` model using local `cargo` and `rustc`. It checks sequentially consistent schedules. It does not cover every weak-memory execution.
- **Ordinary Cargo wrapper (`danger build` / `check` / `test`):** Delegates untouched to your installed `cargo`/`rustc` with zero runtime overhead. Plain `danger check --workspace --json` gives agents structured JSON around `cargo check` (`outcome: "type_checked"`), **not** schedule exploration.
- **Optional Linux x86-64 Rattle backend:** Direct Rust MIR exploration (`--explorer mir`), mixed `.rs` + `mod foo;` `.dg` crates ([`examples/mixed_cargo`](../examples/mixed_cargo)), and whole-program memory-safety proofs (`--verdict`) require a Linux Rattle toolchain (see [backends.md](backends.md)).

## Copy-paste prompt for Claude Code / Codex

> Run `danger demo --source` (or `danger example mpmc_queue -o src/queue.dg`) to inspect `.dg` syntax. Then write a small, self-contained `.dg` model in `src/` for the concurrent handoff in `<file.rs>`. Keep `model { ... }` bounds small (2–3 threads/items), add an `invariant` stating the safety property, and add a `variant bug;` that deliberately breaks it. Iterate with `danger test src/<name>.dg --json` until `complete == true && failed == 0`, then summarize the failing counterexample, the fix, and any modeling assumptions.

## Drop-in `CLAUDE.md` / `AGENTS.md` snippet

```markdown
## Concurrency verification (Danger)
- Before merging tricky lock/atomic/queue/state-machine changes, model the coordination protocol
  in a small self-contained `.dg` file under `models/`.
- Inspect valid `.dg` syntax with `danger demo --source` or `danger example` before writing a new model.
- Always include at least one positive `expect [] => pass;` and one fault-injection
  `expect [bug_variant] => violates <invariant>;` so the model proves it can catch the bug.
- `danger check models/<file>.dg --json` answers each claim in `claims[]`. Follow `next` until none is
  `undecided` or `broken`. A `stuck` step of a failed proof is not a bug: the program may never take it.
- Verify with `danger test models/<file>.dg --json` and require `.complete and .failed == 0`.
  (Note: the local explorer runs each `expect` in both `coarse` and `fine` atomicity modes, so 2 `expect` lines produce 4 checks.)
- Then run `danger audit models/<file>.dg --json`. A pass means little if the claims say too little: the
  audit breaks the program on purpose and lists each break no claim notices, with a checked line to add
  in `next`. Repeat until `.exit_code == 0`. Never weaken a claim to make a run pass.
- Replay any failing case with the exact argv array in `.results[].replay`.
```

## The loop: settle every claim

`danger check FILE --json` answers each claim of the model by name: what the file declares, and
`panic`, `overflow`, `deadlock` and `leak`. The exit code says what to do:

| Exit | Do this |
|---|---|
| 0 | Nothing. Every claim is settled or accepted in the source |
| 1 | Fix the program. `claims[]` with `outcome: "broken"` has a `trace`, which is a real run |
| 2 | Do what `next` says for each claim with `outcome: "undecided"`, then check again |
| 3 | Read the reason. The checker does not cover what the program does |
| 4 | Fix the input or the command line, or install the tool it names. No claim was tried |

```sh
danger check src/queue.dg --json | jq '.claims[] | select(.outcome != "settled") | {id, outcome, file, line, reason, next}'
```

- One run lists every broken claim it can find, each with its own trace. Fix `panic` and `overflow` first:
  nothing else is settled while a run ends in one.
- If the search does not end, use `--prove`, which can settle a claim for every number of steps. When the
  reason says that a word `kept growing`, do not raise `--max-states`. Never read `undecided` as a pass.
- `stuck` is a step that a proof could not rule out. The program may never take it, so do not "fix" it.
  State the fact that rules it out as `lemma NAME: ..;`. If you believe that a run does reach it, shrink the
  model until the search finds the run.
- `scope: "model"` holds for the model's values only, and `constrained` only within its `constraint`s.
- When a gap is acceptable, write `accept CLAIM: "REASON";` in the file. Do that only for a gap that a person
  would sign off on, and say so in your summary. It never excuses a broken claim.

## Minimal `.dg` syntax cheat sheet

```rust
param ROUNDS: u64 = 100_000;   // native value
model { ROUNDS = 2; }          // small bound for exhaustive exploration
variant racy;                  // toggled via --variant racy or expect [racy]

shared count: u64 = 0;         // atomic shared state (or shared lock_var: mutex T = ...;)
aux expected: u64 = 0;         // model-only ghost state (erased in native builds)

proc worker[i in 0..2] {       // indexed concurrent threads (0, 1)
    let mut n: u64 = 0;        // locals live across interleavings need explicit types locally
    while n < ROUNDS {
        if racy {
            let seen: u64 = load count;
            store count = seen + 1;
        } else {
            fetch count += 1;
        }
        aux { expected += 1; }
        n += 1;
    }
}

invariant nothing_lost: !(worker[0].done() && worker[1].done()) || count == 2 * ROUNDS;

expect []     => pass;
expect [racy] => violates nothing_lost;
```

### Core operations (inside `proc` blocks for `--explorer local`)
- **Atomics:** `load x`, `load @acquire x`, `store x = v`, `store @release x = v`, `fetch x += 1`, `cas x: old -> new`, `load x until |v| v > 0`.
- **Locks:** `shared m: mutex State = State::new();` with `lock m { m.field += 1; }`.
- **Messages:** `proc rx { receive { Msg::Ping(x) => { ... } } }` and `send rx, Msg::Ping(1);`.
- **Specifications & liveness:** `spec Name { ... }`, `refines Name { ... }`, `property live: eventually (...);`.
- **Built-in reference models:** run `danger example` to list (`counter`, `peterson`, `mpmc_queue`, `epoch_reclamation`, `alternating_bit`, `termination`, `paxos`).

## Structured JSON feedback loop

```sh
# Run every expect line (coarse + fine) and fail CI/agent loop unless all match with full verdicts
danger test src/queue.dg --json > results.json && \
  jq -e '.complete and .failed == 0 and .passed > 0' results.json

# Inspect a single failing trace in human-readable form
danger check src/queue.dg --variant bug

# Or in JSON (check .overall, .claims, .exit_code)
danger check src/queue.dg --variant bug --json
```

See [cli.md](cli.md) for the full JSON schema and exit codes.
