# Auditing claims

A pass says that every claim holds. It does not say that the claims ask enough. `danger audit`
measures that: it breaks the program on purpose, one bug at a time, and reports every break that no
claim notices.

```sh
danger audit queue.dg
```

```
No claim notices this break:
  break_worker_split_count  queue.dg:3: `fetch count += 1` becomes a load and a separate store
    the program ends with count = 1, which was only ever 2
  the run:
    ...
  next: add `invariant suggested_1: !(forall p in worker { p.done() }) || count == 2;`
        It holds here and fails with this break.
```

Do what `next` says, under a name that says what the claim means. The line was checked before it
was shown: the program keeps it, and the break does not. If it needs a `label`, `next` names the line that
the label goes before. A long line that compares many values describes the one state that gives the break
away: read it as an example, and claim what is wrong about that state.

`danger test FILE.dg` runs a quick audit once every case matches, and prints a short notice when it
finds a gap. The notice does not change its exit code. The quick audit covers models of up to 2,000
states. It does not run for the models of a Cargo package or with `--explorer mir`.

That audit reads the generated checker instead of compiling it, so a small model costs no `rustc`. It
runs the same generated code on the same explorer, and gives up on whatever it does not know, or after a
second. Then the checker is compiled as for `danger audit`, whose answers never rest on the interpreter.

`danger audit PACKAGE` takes the directory or the `Cargo.toml` of a Cargo package and audits each `.dg`
model under its `src/`. `--variant` and `--model` choose the one model that has them. The exit code is
that of the model to look at first: one that breaks a claim, then an error, a gap, a refusal.

Breaks multiply the states to search. When the default `model` block is too large for an audit, give
the file a smaller one named `audit`. Audits use it, and nothing else does:

```rust
model { ROUNDS = 3; WORKERS = 3; }
model audit { ROUNDS = 1; WORKERS = 2; }
```

## The breaks

Each break stands for a mistake that real concurrent code contains.

| Id | What changes |
|---|---|
| `split` | An atomic update or a compare-and-swap becomes a load and a separate store |
| `drop` | A store or an update does not write |
| `nowait` | A wait goes on without its condition |
| `unchecked` | A compare-and-swap writes without comparing |
| `unguarded` | An `if` on something that was just read, or that a lock protects, is always taken |
| `unlocked`, `held` | A region runs without its lock, or never gives it back |
| `stale` | A region with steps of its own, such as an inner lock, runs without its lock and works on what it read at its start |
| `unsent`, `unstarted` | A message is not sent, or a process not started |
| `reorder` | Two neighboring shared operations change places |
| `early` | A publishing store moves ahead of the stores it publishes |
| `bound`, `short` | A comparison is off by one, or a loop ends one round early |
| `equal`, `either` | `==` and `!=`, or `&&` and `\|\|`, are exchanged in a condition |
| `arm` | A case of a `match` is taken for the `_` case, or a case or a received message does nothing |
| `relaxed` | The ordering of an operation becomes `relaxed` |
| `turned` | A comparison in an invariant, a transition or an `assert!` is turned around. The program stays as it is |

An id is `break_PROCESS_KIND_PLACE`, with a number when there are several. It does not contain a
line number, so it survives edits elsewhere in the file.

## What each answer means

- **noticed**: a claim fails on a real run of the broken program.
- **unnoticed**: a process, the end or the progress of the program shows a difference, and no claim
  fails. This is a gap.
- **unread**: shared state gets values it never had, or a process stands at a label or finishes with
  shared state it never had there. No process reads the difference, but a claim can. This is a gap.
- **fewer**: nothing new happens, but some ends of the program are out of reach, as when a message is
  not sent and the program may lose it anyway. In a program that never ends, a shared value or a
  label counts too if no run reaches it any more, or if a run can come to where it is out of reach
  for good. No claim about every run can notice this. Make what is lost certain and claim it with a
  `property`, or accept the break.
- **unreceived**: only messages that nobody receives differ. No claim can name them.
- **untested**: a comparison in a claim is turned around and the claim still holds, so nothing depends
  on that part of it. Remove the part, let the model reach what it is about, or accept the break.
- **undecided**: the search stopped at its bound, and so did a second one with a bound sixteen times as
  large. The break is never counted as noticed. The bound is a memory bound as well as a number of
  states: the states of the original may take 1536 MB (6144 MB with `--max-states`), and those a
  break adds a share of the rest, so a model whose states are large stops there whatever
  `--max-states` says. The report then gives the size of one state, and `--memory-mb N` sets the
  bound. A break whose own new states ran out is named with how many it reached, apart from those
  left open only because the original was.
- **refused**: the checker gives the broken program no pass, because its weak accesses race, a
  `leads_to` is never triggered or a process goes around forever between two steps.
- **same**: the broken program shows nothing that the original does not.
- **never run**: the model never reaches the statement, so no claim is tested on it.

The result is STRONG only if every break is noticed, refused, never run, the same or accepted.

A model that is a `spec` alone has no process, so an audit has nothing to break: the result is
NOTHING TO BREAK (exit 2), never STRONG. Write a `variant` for each mistake that matters and
`expect [VARIANT] spec NAME => violates CLAIM;`.

A break is unnoticed only if the broken program does at least one of these:

- A process reads a value that it never read at that statement: with a `load`, a kept result of a
  `cas`, `fetch` or `swap`, a wait, the condition of an `if` or a loop, a `receive`, or on entry to a
  `lock` region that looks at it. It does not matter whether the program goes on to use the value.
- A process reaches a position with a value in a local, or a combination of values, that it never had
  there.
- Two processes, three, or all of them, have values in their locals that they never had at the same time
  where they stand. Two takers of one slot, two leaders and two equal tickets are found this way,
  though each process alone looks as it did before. If the processes never stood at those places
  together, this is not counted.
- Two processes are at a label of the same name at once, and never were before. Name the label of a
  region that excludes others the same in every process.
- The run ends with shared or `aux` state, or with locals, that it never ended with.
- A process can stay unfinished, or away from a label, forever, where every fair run used to bring
  it there.
- In a program that never ends, a shared value can stay away forever, where every fair run used to
  come back to it. `always eventually` notices this.

A failed round of a loop that only looks, or tries a compare-and-swap, until one works does not
count: what it read is thrown away. Its last round does. The result of a `fetch` or a `swap` that the
program does not keep does not count either.

The comparison is approximate in these ways:

- It holds for the values of the `model` block. A difference that needs a larger model is not seen.
- States are compared by 64-bit hashes. A collision could hide a difference. It cannot invent one.
- A break that only changes the order of steps, with every value, label and end as before, is the
  same.
- A lost end is found only in a program that ends, and only by its shared state. In one that never
  ends, lost values are found one cell at a time, among cells with up to 1,024 of them.
- With five or more processes, groups of four or more are compared only as all of them together.
  Groups of three are left out too when there are more than 30 million of them in all states, as with
  ten processes and 250,000 states.
- An unlock that a process has yet to do is not among the values it has.

## Memory orderings

The audit makes each operation `relaxed` that is not, one at a time. The local checker refuses a program
whose weak accesses race, and one without such races runs as it did before. So the answer is **refused** if
another process can come to a conflicting operation on the same location at the same time, and the ordering
matters. Otherwise it is **same**, and the report lists the line as one that could be `relaxed`. The checker may
still refuse that program if only a message puts the two accesses in order, because it does not follow
messages.

Neither answer says that a claim would notice a wrong ordering. A model that is judged by `--explorer mir`,
such as one that relies on acquire and release, is refused by the audit, and nothing measures its claims.

## Programs that catch panics

Only the MIR explorer runs a file with `#![panic(unwind)]`, so the audit writes each broken program to a
file of its own and checks that as `danger check --explorer mir` does. It needs a Danger build of Rattle.
The answers say less than those of the local checker:

- **noticed** and **refused** mean what they mean above.
- **unnoticed** is every other break, also one that makes no difference. `next` names the file with the
  broken program. Write a claim that it breaks, or accept the break.
- The process of a `held` break stops at the end of the region, with the lock.
- A break in a `machine` is **undecided**.
- There are no suggested claims, and `danger test` runs no quick audit.

A model that calls code of its package is still refused.

## Claims and variants

The audit also reports a claim that no process can change, one that its type alone makes true, and
a `variant` that no `expect` line runs.

## Accepting a gap

```rust
accept break_worker_drop_hint: "the hint only saves a retry";
```

The reason is shown in every audit. An acceptance of a break that a claim notices, that is the
same or that does not exist is an error, so it goes away once it has done its job. `accept` with
the name of a variant accepts that no `expect` line runs it.

## Mutating functions

```sh
danger audit FILE.dg --mutate decide,step --json
```

`--mutate` measures the claims about named functions instead of breaking the processes. It changes
one site of their bodies at a time: each `==`, `!=`, `<`, `<=`, `>`, `>=` to its neighbours, `&&`
and `||` to each other, `true` and `false`, and each integer literal by one up and one down. A
site is named `f@LINE:COLUMN:FROM->TO`, the line counted from the function's first and the column in
characters. Each mutant is

- `killed` when the prover or the explorer finds a run that breaks a claim,
- `survived` when every claim that it reaches is proved,
- `equivalent` when it is not killed and the file lists it: `// equivalent: SITE REASON`,
- `undecided` when the prover leaves a claim open and no run of the model's values breaks one,
- `invalid` when Danger or rustc refuses it,
- `unreached` when no claim can call the function.

The file is lowered and proved once. Each mutant is proved in the same process, with no checker to
build, and only for the invariants that can call the changed function. Those that cannot keep the
original's answer. When a process, a lemma or an initial value calls it, every claim is proved
again. The explorer runs only for an undecided mutant, unless `--no-explore`. `--only PREFIX` keeps
the sites whose names start with it, `--limit N` the first N, and `--jobs N` judges N at a time.
The score is the share of killed mutants among those neither invalid nor equivalent. The exit code
is 0 when every mutant is killed, equivalent or invalid, 1 when the original breaks a claim, and 2
otherwise.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | Every break is noticed, the same, refused, never run or accepted |
| 1 | The program itself breaks a claim |
| 2 | A gap or an undecided break is left |
| 3 | The checker refuses the program |
| 4 | The input is not valid, a tool is missing or an acceptance is stale |

`--json` prints the same facts as one object, with whole runs. `breaks` lists every break with its
`status`, `run`, `claim` and `next`. For a package `models` lists one such object for each model.
