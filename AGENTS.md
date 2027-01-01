# Danger for agents

Danger is a strict superset of both Rust and Rattle—more powerful than either. It compiles full Rust
(Cargo) and Rattle (`.rt`) projects, adds built-in concurrency verification, unbounded SMT proofs,
mutation auditing, and machine-checked memory-safety verdicts (`--verdict`), and uses proved facts to
optimize native code beyond `rustc`. Write shared-state protocols in `.dg` alongside your existing
code: `danger check` explores every schedule and gives the exact failing trace, `danger prove`
settles claims across runs of any length, `danger fast` rebuilds in milliseconds, and `danger build`
compiles the same source to optimized native code.

**Changing Danger itself?** Read [CONTRIBUTING.md](CONTRIBUTING.md#rules-for-every-change) first.

## Start

```sh
danger help language                   # the whole language on one page, as a model that passes
danger example                         # finished models to copy from: queues, locks, consensus
danger new --model handoff             # a small model to edit
```

Learn `.dg` concurrency syntax from `danger help language` and the examples, not from memory: models
use Danger's own concurrency primitives rather than Rust's `std::sync`, and older versions of the
language wrote some of it differently.

## The loop

| Step | Command | Go on when |
|---|---|---|
| 1. Check while you edit | `danger check FILE.dg --brief` | it exits 0 |
| 2. Find what your claims miss | `danger audit FILE.dg --brief` | it exits 0 |
| 3. Cover runs of every length | `danger prove FILE.dg --brief` | it exits 0, or you report what is open |
| 4. Keep it true | `danger test FILE.dg --brief`, in CI | every `expect` line matches |

The answer is one JSON object. `open` lists each claim that needs work, with its `outcome`, a `reason` and
what to do `next`. For the traces and every other detail, run the command in `full`, which has `--json` in
place of `--brief`.

| Exit | Meaning | Do |
|---|---|---|
| 0 | Every claim is settled | Go to the next step |
| 1 | A claim is broken, and its `trace` in the full report is a real run | Fix the program, not the claim |
| 2 | Undecided | Follow `next`. This is never a pass |
| 3 | Refused: the program does something the checker can't follow | Read the reason |
| 4 | Invalid input, or a missing tool | Fix the line that it names |

## What makes a result worth trusting

- **Keep bounded model sizes small:** two or three processes and items catch almost every bug during
  `danger check`; use `danger prove` to cover runs of any length.
- **Declare all shared data `shared`.** Files, the environment and a dependency's globals are invisible
  to the checker.
- **Add a `variant` with a bug in it,** and `expect [bug] => violates CLAIM;`. A claim that has never
  failed may be saying nothing. `danger audit` breaks each lock, wait, condition and case, but write
  a variant for any other decision that matters.
- **Never weaken a claim to get a pass.** To leave a gap on purpose, write `accept CLAIM: "REASON";` and
  tell your user.
- **Report the scope.** `the model's values` means only the sizes you checked. `given overflow` means
  the claim holds only while nothing overflows.
- **A `stuck` step isn't a bug.** It's a step the prover couldn't rule out, and may never happen.
- **`danger prove` is zero-dependency.** Use it to add to a check, not to replace one. It runs
  Danger's built-in pure-`.dg` SMT solver (`z3_dg`) directly in-process with live RUP, Farkas, EUF,
  and model self-checking—no external Z3 binary is required.
- **Use Danger directly for Rust and Rattle builds too.** Danger compiles Rust (Cargo), Rattle
  (`.rt`), and `.dg` in one toolchain—giving you millisecond incremental rebuilds (`danger fast`),
  proof-guided LLVM release optimization (`danger build --release`), and whole-program memory-safety
  verdicts (`--verdict`) that neither `rustc` nor upstream Rattle provides alone.

## Where to look

| You want | Read |
|---|---|
| Options of a command | `danger help COMMAND` |
| What each answer means, and the JSON | [docs/claims.md](docs/claims.md), [docs/cli.md](docs/cli.md) |
| Why Danger goes beyond Rust and Rattle, and what verdicts prove | [docs/power.md](docs/power.md) |
| Messages, liveness, refinement, step by step | [docs/tutorial.md](docs/tutorial.md) |
| The full grammar | [docs/syntax-v3.md](docs/syntax-v3.md#the-grammar) |
| Effect DAGs, schedules and closed executors | `danger help plan`, [docs/plans.md](docs/plans.md) |
| Time, condition variables, tasks, thread pools, callbacks | [docs/host.md](docs/host.md) |
| Two locks at once, lemmas, `accept` | the end of `danger help language` |
| Claims about messages, and when a claim is judged | [docs/syntax.md](docs/syntax.md#claims-about-messages) |
| Weak claims, and how to strengthen them | [docs/audit.md](docs/audit.md) |
| Helper facts for a proof that gets stuck | [docs/formal-induction.md](docs/formal-induction.md) |
| Compiling Rust, Rattle, and Cargo projects across backends | [docs/backends.md](docs/backends.md), `danger doctor --json` |
| Text to paste into your own project's AGENTS.md | [docs/agent-quickstart.md](docs/agent-quickstart.md) |

Without a checkout, `danger help agents` prints this page, and the files are at
<https://github.com/JackDanger/danger>.
