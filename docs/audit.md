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
was shown: the program keeps it, and the break does not.

`danger test FILE.dg` runs a quick audit once every case matches, and prints a short notice when it
finds a gap. The notice does not change its exit code. The quick audit covers models of up to 2,000
states. It does not run for the models of a Cargo package or with `--explorer mir`.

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
| `unguarded` | An `if` on something that was just read is always taken |
| `unlocked`, `held` | A region runs without its lock, or never gives it back |
| `unsent`, `unstarted` | A message is not sent, or a process not started |
| `reorder` | Two neighboring shared operations change places |
| `early` | A publishing store moves ahead of the stores it publishes |
| `bound`, `short` | A comparison is off by one, or a loop ends one round early |

An id is `break_PROCESS_KIND_PLACE`, with a number when there are several. It does not contain a
line number, so it survives edits elsewhere in the file.

## What each answer means

- **noticed**: a claim fails on a real run of the broken program.
- **unnoticed**: a process or the end of the run shows a difference, and no claim fails. This is a
  gap.
- **undecided**: the search stopped at its bound. The break is never counted as noticed.
- **refused**: the checker gives the broken program no pass, because its weak accesses race or a
  `leads_to` is never triggered.
- **change nothing**: no process can tell the broken program from the original.
- **never run**: the model never reaches the statement, so no claim is tested on it.

A break changes something only if the broken program does at least one of these:

- A process reaches a position with a value in a local that something reads, or a combination of
  such values, that it never had there.
- Two processes are at a label of the same name at once, and never were before. Name the label of a
  region that excludes others the same in every process.
- The run ends with shared or `aux` state it never ended with.
- A process can stay unfinished, or away from a label, forever, where every fair run used to bring
  it there.

Shared state that differs for a while and that nothing reads is not reported. Neither is a break
that only takes behavior away without losing progress. Both are counted under "change nothing".

The comparison is approximate in these ways:

- It holds for the values of the `model` block. A difference that needs a larger model is not seen.
- States are compared by 64-bit hashes. A collision could hide a difference. It cannot invent one.
- Messages left in a mailbox at the end are not part of the end.

## Memory orderings

The audit does not weaken orderings. The local checker explores sequentially consistent runs. It
refuses a program whose weak accesses race, and a program without such races behaves the same under
the weaker ordering, so a weakened ordering is never passed in silence there. A model that is
judged by `--explorer mir`, such as one that relies on acquire and release, is refused by the
audit, and nothing measures its claims.

## Claims and variants

The audit also reports a claim that no process can change, one that its type alone makes true, and
a `variant` that no `expect` line runs.

## Accepting a gap

```rust
accept break_worker_drop_hint: "the hint only saves a retry";
```

The reason is shown in every audit. An acceptance of a break that a claim notices, that changes
nothing or that does not exist is an error, so it goes away once it has done its job. `accept` with
the name of a variant accepts that no `expect` line runs it.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | Every break is noticed, changes nothing or is accepted |
| 1 | The program itself breaks a claim |
| 2 | A gap or an undecided break is left |
| 3 | The checker refuses the program |
| 4 | The input is not valid, a tool is missing or an acceptance is stale |

`--json` prints the same facts as one object, with whole runs. `breaks` lists every break with its
`status`, `run`, `claim` and `next`.
