# Use Danger in your own project with an agent

[AGENTS.md](../AGENTS.md) teaches an agent the commands and how to read their answers. This page has text to
paste into your own project.

In a Rust checkout, run `danger` to see the available checks. A bare `danger check` type-checks Rust when no models are present. With models under `src/` it explores their default cases. `danger init --model NAME` adds a small model, `src/NAME.dg`. Use `danger test --json` to compare declared expectations, including fault cases.

## What works out of the box (macOS, Linux, Windows)

- **Local model checker (`danger check` / `danger test --json`):** Explores the bounded schedules of each self-contained `.dg` model using local `cargo` and `rustc`. It checks sequentially consistent schedules. It does not cover every weak-memory execution.
- **Cargo commands (`danger check` / `test`):** Wrap your installed Cargo. Plain `danger check --workspace --json` gives agents structured JSON around `cargo check` (`outcome: "type_checked"`), **not** schedule exploration. `danger build` of a package compiles with Danger's LLVM backend, which needs the toolchain below; add `--backend rustc` to use your own rustc.
- **Prebuilt toolchain (Apple Silicon macOS, x86-64 Linux):** `danger toolchain install` adds the LLVM and Rattle backends. Rust MIR exploration (`--explorer mir`), mixed `.rs` + `.dg` crates ([`examples/mixed_cargo`](../examples/mixed_cargo)) and memory-safety proofs (`--verdict`) need it (see [backends.md](backends.md)).

## Copy-paste prompt for Claude Code / Codex

> Run `danger help agents` and `danger help language`. Then write a small, self-contained `.dg` model in `src/` for the concurrent handoff in `<file.rs>`. Keep `model { ... }` bounds small (2–3 threads/items), add an `invariant` stating the safety property, and add a `variant bug;` that deliberately breaks it. Iterate with `danger test src/<name>.dg --json` until `complete == true && failed == 0`, then summarize the failing counterexample, the fix, and any modeling assumptions.

## Drop-in `CLAUDE.md` / `AGENTS.md` snippet

```markdown
## Concurrency verification (Danger)
- Before merging tricky lock/atomic/queue/state-machine changes, model the coordination protocol
  in a small self-contained `.dg` file under `src/`.
- Run `danger help agents` and `danger help language` before writing a new model.
- Always include at least one positive `expect [] => pass;` and one fault-injection
  `expect [bug_variant] => violates <invariant>;` so the model proves it can catch the bug.
- `danger check src/<file>.dg --json` answers each claim in `claims[]`, and lists old syntax in `deprecations[]`, if there is any. Follow `next` until none is
  `undecided` or `broken`. A `stuck` step of a failed proof is not a bug: the program may never take it.
- Verify with `danger test src/<file>.dg --json` and require `.complete and .failed == 0`.
  (Each `expect` runs in both `coarse` and `fine` steps, so 2 lines give 4 results. An `expect .. => proved` line runs once.)
- Then run `danger audit src/<file>.dg --json`. A pass means little if the claims say too little: the
  audit breaks the program on purpose and lists each break no claim notices, with a checked line to add
  in `next`. Write it with the model's `param`s where it has their numbers. Repeat until `.exit_code == 0`.
  Never weaken a claim to make a run pass.
- `danger prove src/<file>.dg --json` covers runs of every length. It can exit 0 with claims in `not_checked`:
  `danger check src/<file>.dg --prove` settles those. Commit the `.proof` file that it writes.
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
  reason says that a word `kept growing`, do not raise `--max-states`: bound each word it names. Never read `undecided` as a pass.
- `stuck` is a step that a proof could not rule out. The program may never take it, so do not "fix" it.
  State the fact that rules it out as `lemma NAME: ..;`, or `lemma NAME by A, B: ..;` if it rests on those claims alone. If you believe that a run does reach it, shrink the
  model until the search finds the run.
- `scope: "model"` holds for the model's values only, and `constrained` only within its `constraint`s.
- When a gap is acceptable, write `accept CLAIM: "REASON";` in the file. Do that only for a gap that a person
  would sign off on, and say so in your summary. It never excuses a broken claim.

## The language

`danger help language` prints the whole language on one page. It's a model that Danger's own tests
check, so it always matches the version you run. `danger example` lists finished models, and
`danger example NAME` prints one.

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
