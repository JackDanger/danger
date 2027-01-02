# Danger for agents

Danger finds and rules out concurrency bugs. You write the part of a program that shares state as a small
model in a `.dg` file: processes, the state they share, and claims about it. `danger check` explores every
schedule at small sizes and gives the trace of a failure, `danger prove` looks for a proof that covers runs
of every length, and `danger build` compiles the same file to native code. It also builds Rust (Cargo) and
Rattle (`.rt`) projects, and checks Go.

**Changing Danger itself?** Read [CONTRIBUTING.md](CONTRIBUTING.md#rules-for-every-change) first.

## Start

```sh
danger help language                   # the whole language on one page, as a model that passes
danger example                         # finished models to copy from: queues, locks, consensus
danger new --model handoff             # a small model to edit: give it an `invariant` first
```

Learn `.dg` concurrency syntax from `danger help language` and the examples, not from memory: models
use Danger's own concurrency primitives rather than Rust's `std::sync`.

## The loop

| Step | Command | Go on when |
|---|---|---|
| 1. Check while you edit | `danger check FILE.dg --brief` | it exits 0 |
| 2. Find what your claims miss | `danger audit FILE.dg --brief` | it exits 0 |
| 3. Cover runs of every length | `danger prove FILE.dg --brief` | it exits 0, or you report what is open |
| 4. Settle what the proof left | `danger check FILE.dg --prove --brief` | it exits 0 |
| 5. Keep it true | `danger test FILE.dg --brief`, in CI | every `expect` line matches |

The answer is one JSON object. `open` lists each claim that needs work, with its `outcome`, a `reason` and
what to do `next`. For the traces and every other detail, run the command in `full`, which has `--json` in
place of `--brief`.

| Exit | Meaning | Do |
|---|---|---|
| 0 | Every claim is settled. From `prove`: each `invariant`, `lemma` and `transition` is | Go to the next step |
| 1 | A claim is broken, and its `trace` in the full report is a real run | Fix the program, not the claim |
| 2 | Undecided. From `audit`: no claim notices some break | Follow `next`. This is never a pass |
| 3 | Refused: the program does something the checker can't follow | Read the reason |
| 4 | Invalid input, or a missing tool | Fix the line that it names |

- **`prove` can exit 0 with claims left.** `open` and `not_checked` name them: often a `property`, or the
  built-in `panic`, `overflow`, `deadlock` and `leak`. Step 4 settles them, by proof or for the model's
  values. `prove` needs at least one claim in the file, and saves its facts in `FILE.proof`: commit it.
- **`audit` suggests claims with the model's numbers in them,** such as `sum == 3`. Write them with your
  `param`s, as `sum == ITEMS * (ITEMS + 1) / 2`, or `prove` finds other values that break them.
- **When `prove` is stuck,** say what it does not know as a `lemma`, often what a local is at a point:
  `lemma counts: forall c in 0..2 { client[c].at("start") || client[c].done() || client[c].answered == client[c].n };`

## What makes a result worth trusting

- **Keep the model small:** two or three processes and items catch almost every bug in `danger check`.
  `model { N = 2; constraint N <= 1_000_000; }` checks `N = 2` and lets a proof rely on the limit.
- **Declare all shared data `shared`.** Files, the environment and a dependency's globals are invisible
  to the checker.
- **Add a `variant` with a bug in it,** and `expect [bug] => violates CLAIM;`. A claim that has never
  failed may be saying nothing. `danger audit` breaks each lock, wait, condition and case, but write
  a variant for any other decision that matters.
- **Never weaken a claim to get a pass.** To leave a gap on purpose, write `accept CLAIM: "REASON";` and
  tell your user.
- **Report the scope.** `the model's values` means only the sizes you checked. `given overflow` means
  the claim holds only while nothing overflows. `limits` in a proof's answer names the values it holds for.
- **A `stuck` step isn't a bug.** It's a step the prover couldn't rule out, and may never happen.

## Where to look

| You want | Read |
|---|---|
| Options of a command | `danger help COMMAND` |
| What each answer means, and the JSON | [docs/claims.md](docs/claims.md), [docs/cli.md](docs/cli.md) |
| What is proved, checked and trusted | [docs/power.md](docs/power.md) |
| Messages, liveness, refinement, weak orderings, step by step | [docs/tutorial.md](docs/tutorial.md) |
| What each construct means, and the full grammar | [docs/syntax.md](docs/syntax.md), [docs/syntax-v3.md](docs/syntax-v3.md#the-grammar) |
| A request and its reply, message types, timeouts | [docs/syntax.md](docs/syntax.md#selective-receive) |
| Effect DAGs, schedules and closed executors | `danger help plan`, [docs/plans.md](docs/plans.md) |
| Time, condition variables, tasks, thread pools, callbacks | [docs/host.md](docs/host.md) |
| Two locks at once, lemmas, `accept` | the end of `danger help language` |
| Claims about messages, and when a claim is judged | [docs/syntax.md](docs/syntax.md#claims-about-messages) |
| Weak claims, and how to strengthen them | [docs/audit.md](docs/audit.md) |
| Helper facts for a proof that gets stuck | [docs/formal-induction.md](docs/formal-induction.md) |
| Building Rust, Rattle and Cargo projects, and setup | [docs/backends.md](docs/backends.md), `danger doctor --json` |
| Text to paste into your own project's AGENTS.md | [docs/agent-quickstart.md](docs/agent-quickstart.md) |

Without a checkout, `danger help agents` prints this page, and the files are at
<https://github.com/JackDanger/danger>.
