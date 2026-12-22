# Local state exploration benchmark

From a checkout with a release CLI, Python 3 and Cargo, run

```sh
python3 bench/state_space.py --cli target/release/danger
python3 bench/state_space.py --cli target/release/danger --fine --repeat 3 --json
python3 bench/state_space.py --cli target/release/danger --large
python3 bench/state_space.py --cli target/release/danger --large --liveness --cycle
```

The script generates models with `expect [] => pass` and runs
`danger check --explorer local --json`. Each of W workers increments a shared
counter N times. A worker has N + 2 positions including its initial and done
states. The counter follows from those positions. The grid therefore has
`(N + 2)^W` states and `W × (N + 1) × (N + 2)^(W − 1)` transitions.

| Model | Workers | Increments each | States | Transitions |
|---|---:|---:|---:|---:|
| chain | 1 | 2,000,001 | 2,000,003 | 2,000,002 |
| square | 2 | 1,024 | 1,052,676 | 2,103,300 |
| long (`--large`) | 1 | 50,000,001 | 50,000,003 | 50,000,002 |

The default run must pass with these counts. For chain and square, three
more runs use a 32 MiB state memory budget. With disk spill, an exact
`--max-states` limit must pass and one fewer must return `incomplete` at
that limit. A zero disk budget must report `incomplete` due to storage
with no verdict or state count. See the [state budget proof](../proofs/src/StateBudget.antt)
and [local state storage](../docs/explorer.md#local-state-storage).

With `--liveness` the model also checks eventual completion and that the
count stays at the final value. The benchmark requires both verdicts on
successful runs. It also checks that the 32 MiB grid run pages liveness
edges to disk. See [liveness storage](../docs/explorer.md#liveness-storage).

Add `--cycle` to include a single worker that loops forever reading
the final count. This case checks both liveness properties, including
when `--liveness` is omitted. It has 2,000,004 states and transitions,
or 50,000,004 with `--large`. The same option also checks a counter
that resets and counts up again forever. This ring has 2,000,003
states (50,000,003 with `--large`) and as many transitions. It must
keep reaching both the midpoint and the upper limit and reset after
each visit to the upper limit.

An untimed one-state check builds each checker. Timed runs include CLI
startup and reuse the build. `--repeat` reports median wall time and states
per second. `--json` includes every timing sample, the state limit and the
verified transition count for completed checks. Any unexpected result
or file left in the scratch directory fails the benchmark.

Use `--work-dir DIR` to choose an existing parent for temporary builds and
scratch files. Allow space for the checker's 4 GiB free-space reserve,
builds and up to 1.54 GiB of state records for `--large`. The script sets
private target and scratch directories and clears inherited
`DANGER_STATE_MEMORY_MB` and `DANGER_STATE_DISK_MB` before each case.

## Measurements on an AMD EPYC 7282

These are medians for release checkers pinned to a single CPU on a shared
Linux host. The two versions ran in alternating order on that same CPU
without rebuilding between samples. [Raw timings](state-space-epyc.csv)
include process startup and exclude compilation. Both versions explored
the same states and transitions. The reference runtime at `489fda8e`
merged equal fingerprints. The runtime and model generator at `f07c47f4`
also compare state values and can spill the discovery log.

| Model | States | Transitions | Samples per version | Reference | Exact |
|---|---:|---:|---:|---:|---:|
| Chain | 2,000,003 | 2,000,002 | 9 | 790 ms | 732 ms |
| Square | 1,052,676 | 2,103,300 | 9 | 631 ms | 580 ms |
| [Paxos](../examples/paxos.dg) | 4,725,817 | 22,130,195 | 5 | 43.69 s | 33.96 s |

For Paxos, median peak resident memory fell from 902 to 257 MiB.
The default model used three acceptors and two proposers. To run this
case separately, use `danger check examples/paxos.dg --explorer local`.

The long chain passed with **50,000,003 states** and 50,000,002 transitions.
One warm run of `bench/state_space.py --large` took 20.74 seconds for that
case. This model has one outstanding state at a time. A branching
protocol can take much longer per state, and checking liveness requires
extra memory for edges. The local and MIR checkers have different storage
requirements. See [how each checker stores states](../docs/explorer.md#local-state-storage).

## Large loops

These measurements used the original two liveness properties on each
model, before the midpoint check was added.
[Four paired rounds](liveness-epyc.csv) used the same core for both
versions and reversed the order on each round. The two experiments ran
separately on a shared AMD EPYC 7282. Each cell reports a median. The
checker's own timer excludes building the model. Peak RSS comes from
GNU time and includes CLI startup.

| Model | States and transitions | Change | Time before | Time after | Peak MiB before | Peak MiB after |
|---|---:|---|---:|---:|---:|---:|
| Final loop | 50,000,004 | `4578d881` → `5cfd0266` | 33.78 s | 23.26 s | 2,582 | 245.5 |
| Repeating counter | 50,000,003 | `5cfd0266` → `eb6d8fa2` | 29.92 s | 22.97 s | 2,968.5 | 250.5 |

For each row, the number of transitions equals the number of distinct
states. The final loop repeatedly reads the completed count. A cycle
cannot include the long prefix. The repeating counter makes the whole
counting range recur. Every return to a lower state number touches the
target of each progress property. Either end of that transition can
satisfy the target. The [proofs](../proofs/src/LivePages.antt) explain
both shortcuts. Neither removes a state from the safety check.

The commit IDs identify the measured runtime sources on `main`.
Other CLI work landed in parallel. These timings use the local explorer
and do not measure the speed of native binaries.

## Repeating counter with a midpoint goal

For the three-property ring, [two paired rounds](ring-midpoint-epyc.csv)
used one core of a shared AMD EPYC 7282 and reversed the order in the
second round. Both runtimes used the same `f0b32156` release CLI and
the ring generated by `680abdb0` with `--large --cycle`. All four runs
passed with 50,000,003 states and as many transitions.

| Runtime | Median checker time | Peak RSS |
|---|---:|---:|
| Return endpoints, `f0b32156` | 27.02 s | 1,603.5 MiB |
| Also check interior goals, `680abdb0` | 23.66 s | 262.25 MiB |

The reset steps from the upper limit to zero. Every subsequent lap
must pass through the midpoint, so a [goal cut](../proofs/src/LiveCuts.antt)
avoids a full cycle search. On this ring, peak RSS fell by 83.6%.
Models that can bypass the goal can still need a full search.
GNU time measured peak RSS and wall time after a one-state warmup.

## Fine-grained Paxos

Run `danger check examples/paxos.dg --explorer local --fine`. Each
[measured run](paxos-fine-epyc.csv) passed with 20,132,271 states and
94,301,628 transitions, including the safety refinement to consensus.
That refinement does not check fairness.

| Runtime | Check time | Peak RSS | Sampled read calls | Peak sampled scratch |
|---|---:|---:|---:|---:|
| Packed frontier, `f07c47f4` | 750.56 s | 256.5 MiB | 553,642,515 | 594 MiB |
| Archive wide queues, `6c6894b0` | 317.68 s | 279 MiB | 151,111,661 | 594 MiB |
| Also archive on distant revisits, `2575900d` | 164.54 s | 283.1 MiB | 4,285,996 | 1,071 MiB |

The slow run spent 357 seconds in the kernel. A distant revisit could
require many reads to rebuild an evicted state. Saving an extra copy of
the compact rows cut sampled read calls by 99.2% and kernel time to
5.27 seconds. This cost about 477 MiB of additional scratch space.

These are single diagnostic runs on a shared machine. The baseline
and subsequent runs used different pinned cores. GNU time recorded CPU
time and maximum RSS. A one-second sampler recorded the process's
`syscr` count in `/proc/PID/io` and sizes of open state files via
`/proc/PID/fd`. Counts are sampled before exit and include cached reads.
They do not measure physical disk traffic.
