# State limits in the runtime engines

The three breadth-first searches in `danger_rt::engines` return `Ok` only
when they finish exploring the reachable graph.

| Function | State limit | Successful result |
| --- | --- | --- |
| [`opt::parallel_bfs`](../crates/danger-rt/src/engines/opt.rs) | `max_states` across all workers | Distinct states |
| [`distributed_engine::explore_network`](../crates/danger-rt/src/engines/distributed_engine.rs) | `FaultConfig::max_states` | Distinct combinations of nodes and messages in flight |
| [`refinement_engine::check_forward_simulation`](../crates/danger-rt/src/engines/refinement_engine.rs) | `max_states` for the concrete system | `SimulationReport` with state, step and stuttering counts |

Use `usize::MAX` for no preset cutoff. This is also the default for
`FaultConfig`. The searches allocate as states arrive. They keep the full
visited set in memory, so available memory and machine index width still
matter. Set an explicit limit if, for example, repeated delivery can keep
increasing a counter. Each call to the successor function must itself finish.

## Reading a result

- `Err(SearchError::Violation(witness))` identifies a failing state in
  `parallel_bfs` or gives a diagnostic in the other two engines.
- `Err(SearchError::StateLimit { visited })` means the search is incomplete.
  A new state needed one more slot. Increasing the limit may uncover a
  counterexample or let the search finish.

The initial state costs one slot. A limit of zero stops before even the
initial check. With a limit of two, a cycle `A → B → A` can finish,
whereas `A → B → C` stops at two states. Invariant checks run once per
distinct state. Refinement checks every concrete edge, including `B → A`
when `A` is already known. The parallel search locks the visited set across
the limit check and insertion, then checks the invariant outside the lock.
If one worker finds a counterexample while another reaches the limit, the
search returns the counterexample.

## Evidence

[`StateBudget.antt`](../proofs/src/StateBudget.antt) proves `exact_budget`
and `no_implicit_cutoff` for finite sequences of discoveries and revisits.
[`EngineLimits.antt`](../proofs/src/EngineLimits.antt) proves
`every_reachable_state` and `every_reachable_edge` by induction on paths.
It assumes a search admits the root, expands and checks every admitted
state, and checks every outgoing edge and admits its destination, or
reports a stop at any of those stages. The proof applies in any expansion
order. It assumes correct state equality and complete successor generation.
The Rust implementation and termination of a given model are outside the proof.

Run `cargo test --release -p danger-rt` for boundary, race and counterexample
regressions, and `proofs/check.sh` for the proofs.
