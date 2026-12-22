# Local state exploration benchmark

From a checkout with a release CLI, Python 3 and Cargo, run

```sh
python3 bench/state_space.py --cli target/release/danger
python3 bench/state_space.py --cli target/release/danger --fine --repeat 3 --json
python3 bench/state_space.py --cli target/release/danger --large
python3 bench/state_space.py --cli target/release/danger --large --liveness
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
states (50,000,003 with `--large`), as many transitions, and two
obligations. It must keep reaching the upper limit and reset after
each visit.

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
