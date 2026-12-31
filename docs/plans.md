# Effect plans and closed executors

Use `danger plan` when the overlap itself is a requirement. Unlike `depth!` and
`work!`, this checks a graph, not arithmetic describing a proposed graph. Try
[the complete executor](plan-example/executor.dg) and [its claim](plan-example/cost.dg):

```sh
danger plan docs/plan-example/executor.dg --json
danger plan docs/plan-example/executor.dg --prove --json
danger plan docs/plan-example/executor.dg --bind small 7,3
danger plan docs/plan-example/executor.dg --trace small docs/plan-example/run.trace
```

Plan modules are a separate `.dg` entry point, not Rust items or `spec` actions.
A single-file version looks like this (save it in its own directory):

```rust
plan install(n: u64, w: Width) {
    let list[n] = effect s3.list;
    let load[n] = effect s3.load after list[i];
    schedule work_conserving(w);
}
claim cost over install {
    paired load after list;
    work[s3.list] == n;
    work[s3.load] == n;
    depth <= 2;
    depth[s3.list] <= 1;
    whenever ready > 0 { active == min(w, ready) }
}
executor Store {
    let small = install(3, 2);
    gate small checks cost;
    expect [serial] small => violates cost.active;
}
```

## Values and edges

A `plan` is a constructor. Bind its immutable result with `let`, pass that
value to a gate or a plant and reinstantiate the same constructor with `--bind`.
Arguments are positional constant expressions; `Width` is a positive `u64`.
The claim uses the plan's parameter names. Counts, policy width and claim right
sides use checked decimal `u64` arithmetic: parentheses, `* / %` before `+ -`,
left associative, plus `ceil_div(a,b)`, `min(a,b)` and `max(a,b)`. Overflow,
underflow, a zero divisor or zero width is invalid. For example a family of
`[ceil_div(n, batch)]` requests and `schedule work_conserving(w * 2);`.

Each `let name[count] = effect resource;` creates one unit request per index
`0..count`, with its own ID. A resource is a name or dotted name, matched
exactly. Append `after` and a comma-separated list of selectors before `;`:

- `list[i]` consumes just the corresponding predecessor, with equal counts.
- `marker[0]` waits for one fixed in-range index (constant expression).
- `load[*]` joins the whole family, including the empty family.

Only earlier families can be predecessors. Duplicate edges, forward references
and `parallel` assertions are invalid. Declaration order alone adds **no edge**.
Use `paired child after parent;` at the beginning of the claim to require exactly
one indexed input from that parent, rejecting a missing edge, a constant index or
an unnecessary barrier even if sampled work and depth would not distinguish them.
The checker cannot infer necessary data dependencies from resource names.

## What passes

- One `work[resource] == expression;` per distinct resource (even at zero count),
  one `depth <= expression;` and optionally `depth[resource] <= expression;`.
  Depth is longest path in **nodes**, zero for an empty graph. Resource depth
  counts only matching nodes on a path but propagates dependencies through other
  resources. Neither is elapsed time or the round count at finite width.
- The final `whenever` clause above is required. Each round starts with all
  unfinished nodes whose parents finished in earlier rounds. Check that the
  policy and claimed widths agree, and dispatch exactly the smaller of that
  width and the ready count. The reference run takes lowest IDs first. All
  selected requests complete at the end of the round. No family-local queues.
- One `executor` in the root file. `include "subdir/file.dg";` inside it names
  each other `.dg` file exactly once, relative to the root's directory, using `/`.
  That **whole directory tree** is the manifest boundary. Use a dedicated tree;
  symlinks, missing files, unlisted `.dg` files, empty modules and non-plan
  declarations are refused. Included files declare plans and/or claims.
- Every plan must be instantiated, every value gated exactly once against a
  claim over its plan, and every claim exercised by a gate with a serial plant.
  The plant dispatches the **same nodes and edges** one at a time through the
  same checker. It must actually violate the named utilization clause. Include
  at least one binding per claim with two ready nodes and two lanes. Other
  bindings can cover zero work or width one without their own plant.

## Trace and output contract

`--trace VALUE FILE` adds a run with **one nonempty line per round** of
whitespace-separated `id:resource` events. IDs start at zero in declaration then
index order. All nodes must occur exactly once with their declared resources;
parents and children cannot share a round. Different ready-node choices are
legal. With `--bind VALUE N,W` the trace uses those decimal arguments instead.
All declared gates still run. The final run is the additional binding or trace.

Output is always one JSON object (`danger.plan.v1`): `executor`, `root`,
`includes`, `runs`, `pass`. Each run identifies `value`, `plan`, `parameters`,
`claim`, `width`, `required_width`, `nodes` (`id`, `family`, `index`, `resource`,
`after` predecessor IDs), `work`/`expected_work`, `depth`/`depth_limit`,
`resource_depth`/`resource_limits`, `trace` (boolean), `rounds` (arrays of IDs),
`serial_violation` (first witness or null) and `failures`. Exit 0 means all
checks passed, 1 a false claim or surviving plant, 4 invalid input including a
malformed or non-DAG trace (diagnostic on stderr instead of a manifest).

With `--prove`, Danger also proves every claim symbolically over all parameter
values (exact mathematical integers via Z3, without materializing any DAG) and
adds a `proofs` array (`plan`, `claim`, `status`, `parameters`,
`counterexample`, `failures`) to the JSON manifest. Each proof checks `paired`
dependencies, `Selection::Same` cardinality equality, `Selection::One` index
bounds, duplicate edges, exact `work[resource]`, critical path `depth`,
`depth[resource]`, and policy/claim width positivity and equality. Exit 0 means
all concrete runs and symbolic proofs passed, 1 a false claim, surviving plant,
or refuted proof obligation, 2 an undecided proof, and 4 invalid input.

Without `--prove`, this checks concrete instances, not all parameter values or all schedules.
Each expansion is limited to one million nodes and four million edges. There
are no replies, durations, external effects or native executor here. A passing
reference run does not imply that a host ran it; a supplied trace only witnesses
the listed unit rounds, not the completeness of instrumentation.
