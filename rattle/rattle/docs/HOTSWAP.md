# Live hot swap between versions of a Rattle program (design)

> [!NOTE]
> This is a design. None of it is implemented in the compiler or the runtime yet. A model in
> AnTT proves obligations 1-5 of section 8, in general over any lens pair and for a worked example:
> see **[hotswap/](../../hotswap/README.md)** (126 declarations, no holes, no axioms; about 0.5 s to
> check). One finding from it: rollbacks in the middle of a trace need an extra condition, that no
> version 1 request changes what `forward` loses (`Stable`), or the stored residual goes stale.
>
> **[tools/trace-back](../tools/trace-back/README.md)** follows this design in a development tool for arm64 macOS, with each
> version in a process of its own. It tries each pair on the real state, and doesn't prove it.

## 1. Goal

Replace version 1 of a running program with version 2 **while it serves requests**, with no
downtime:

- Both versions' code is loaded side by side.
- The state migrates **gradually**, a few units at a time, while requests keep arriving.
- A rollback is gradual too, and it **keeps the changes** made while version 2 was running.
- The whole transition is **proved** when the program is compiled, so nothing about it is checked
  while it runs.

All of this happens in memory, in one process. No database is involved.

## 2. rRETL in brief

rRETL (reversible ETL) comes from [mpedb](https://github.com/punnerud/mpedb). A transform is a
**lens pair** with three functions:

```
forward : S1 -> S2          the new shape of the state
rex     : S1 -> R           exactly what forward loses (the residual)
inverse : (S2, R) -> S1     back again
```

Its laws:

- **Nothing is lost:** `inverse(forward(x), rex(x)) = x`.
- **Edits survive the way back (putback):** for an edited `y'` that the pair can carry,
  `forward(inverse(y', r)) = y'` and `rex(inverse(y', r)) = r`.

**mpedb has already done this between databases.** Its table-set maps (`rretl_map`) mirror tables
into a different schema, with renamed tables and columns and converted values. Changes on either
side flow back through the pairs. A sync run can be bounded, commits as it goes and resumes where
it stopped, so a migration between two systems can run gradually while both are in use. The laws
behind it are checked in Lean: 31 theorems for the kernel and 76 in all
([lean/rretl](https://github.com/punnerud/mpedb/tree/main/lean/rretl)). They cover the two
round-trip laws, composition of pairs, putback for one row, and the rules that decide each row of a
sync: the echo guard, conflicts, deletes, and when a row may be created on the other side. That is
a proof of the model, not of the Rust code that implements it, as mpedb's README says, and some
parts are outside the Lean model, such as rolling a whole run back when one row fails.

In mpedb the pairs that users write are checked on edge values when they are registered, and then
on every row a transform touches. In Rattle they are **proved in AnTT for all states**. That is
the step from "checked on the data we have" to "true for any data". AnTT can also read proofs
translated from Lean (most of Lean's Mathlib is available as an AnTT library), so mpedb's Lean
model is a natural starting point for the Rattle one.

## 3. The state as units

At a safe point (section 6) the program's state is one typed value. Rattle knows the type of all
live data, so this needs no runtime introspection. The state is a store of independent
**units**, such as sessions, records or connections, which refer to each other by key and never by
address. Each unit is in one of three forms:

| Form | Meaning |
|---|---|
| `Old(x : S1)` | not migrated yet |
| `New(y : S2, r : R)` | migrated: version 2's state, with its residual kept in memory beside it |
| `NewBorn(y : S2)` | created after the switch; it has no residual |

The key definition is the **view** of a unit as version 1 sees it:

```
view(Old(x))    = x
view(New(y, r)) = inverse(y, r)
```

Because of the first law, migrating a unit does not change its view. A store that is half
migrated therefore has the same abstract state as before the migration started, at every
moment. This is why the migration may stop, continue or turn around at any point.

## 4. Gradual migration

1. Version 2's code is loaded next to version 1's. Nothing is unloaded.
2. The switch is a single step: new requests go to version 2's entry points. Requests already in
   flight finish on version 1's code (section 6).
3. A background migrator turns `Old(x)` into `New(forward(x), rex(x))`, a few units per tick, so
   there are no pauses.
4. **Read barrier:** when version 2 touches a unit that is still `Old`, it migrates that unit
   first. Version 2's code therefore only ever sees version 2 state, which its types enforce.
5. When no `Old` units are left, version 1's code and the residuals can be dropped. Dropping the
   residuals is the point of no return: until then, a full rollback is possible.

## 5. Gradual rollback

The same machinery runs backwards:

- `New(y, r)` becomes `Old(inverse(y, r))`. Changes made under version 2 are carried back by the
  putback laws.
- Without changes, a full rollback restores the exact original store.
- `NewBorn(y)` units have no residual, so they need a **declared** `down : S2 -> S1`. It may lose
  information, and when it does, the program says so in its type: a rollback that would drop data
  is a visible choice, not an accident.
- A change under version 2 that the pair cannot carry back, so `y'` is outside the pair's image, is
  ruled out by version 2's contracts, or the rollback refuses that unit by name.

## 6. What is mapped, and what is not

| Part of the program | How it moves |
|---|---|
| Heap data and globals | mapped as units, as above |
| Types that did not change | an identity pair with an empty residual, derived by the compiler |
| Types that changed | a lens pair written by hand, with its proofs (a "type diff" between the versions) |
| Local variables of a function in the middle of a call | **not mapped**: the new code has different stack frames. Instead, the swap happens at safe points (below) |
| Long-running loops | an optional declared point at the loop head, whose loop variables become state, mapped like any unit |
| Code | not mapped: loaded side by side; version 1 is unloaded when nothing uses it |
| Code referred to by data (closures, `dyn` objects in the state) | a tagged value: the tag maps from a version 1 function to a version 2 function, and the captured environment is mapped with rRETL |
| Sockets, files, timers | kept, not mapped: the same process keeps holding them |

**Safe points.** A thread is at a safe point between two events, when its stack holds no frame of
version 1's code. The program is written as an event loop, `step(state, event) -> (state, output)`,
or has such loops at its edges. Requests that started on version 1 finish there; new requests start
on version 2. This is ordinary epoch-based switching: no thread is stopped in the middle of a
function.

## 7. What Rattle adds

- **No runtime checks.** Memory safety and the contracts are proved when the program is compiled,
  and so are the lens laws and the steps of the migration.
- **The whole state is known.** Rattle's types say exactly what is live, so "all the state is
  covered" can be proved, not hoped.
- **Contracts carry over the switch.** If version 1's invariant held for `x`, version 2's
  preconditions hold for `forward(x)`, so version 2 starts from a state it accepts.

For programs in other languages, the same scheme works only for state that is declared
explicitly. Without types and proofs, nothing says what else in memory is live.

## 8. Proof obligations

For each pair of versions:

1. **The lens laws** for every changed type.
2. **The view is invariant:** a migration step does not change the view of any unit, so any
   interleaving of migration steps is invisible to version 1's observers.
3. **Refinement** (only when version 2 should behave like version 1, as in a refactor): if version
   2's step on `forward(s)` gives `forward` of version 1's step on `s`, with the same output, then
   any interleaving of requests and migration steps gives the same outputs as running version 1
   alone. This is proved by induction over the trace. When version 2 adds features, only the
   other obligations apply.
4. **Rollback:** changes inside the pair's image survive, and a rollback without changes is exact.
5. **Invariant transfer:** version 1's invariants imply version 2's preconditions after `forward`.
6. **Requests in flight** (later): a request that started on version 1 and ends after units have
   migrated gets an answer consistent with the view.

## 9. Pieces in the runtime and the compiler

- Two function tables, version 1 and version 2, and a version word that is switched atomically.
- A tag per unit (`Old`, `New` or `NewBorn`), a per-unit lock for the migration step, and the
  residual stored beside the unit.
- A migrator task with a budget per tick.
- In the compiler, the type diff between the versions: identity pairs for unchanged types,
  obligations for the changed ones, and a check that every type in the state is covered.

## 10. Beyond one program

The same mechanism scales up. An existing program, or a group of services, plays the part of
version 1, and a Rattle program plays version 2. Traffic moves over gradually, and it can always
roll back.

### 10.1 Migrating an existing program to Rattle

1. **Map the state at the edges.** An existing program has no types or proofs for what it keeps in
   memory, so its internal variables cannot be mapped. Its database, files, network messages and
   configuration can be. rRETL pairs go from those formats to Rattle types. The residual keeps
   what the Rattle version does not understand yet, so nothing is lost on the way over.
2. **Shadow run.** The old and the new program get the same requests, and their answers are
   compared. The old program is the oracle, as the x86 model was the oracle in the arm64 port.
3. **Move unit by unit**, for example one customer or one session at a time. On a mismatch, that
   unit rolls back through `inverse`, keeping its changes.
4. **Translate the code function by function.** AI agents can do this, as they did in the arm64
   port, with the old program as the oracle for each function. Start with unproved builds
   (`--unproved`) and add proofs for the most important parts over time: a gradual path from
   "tested" to "proved".

### 10.2 Merging microservices into one system

The APIs between services are already the explicit edges this method needs. They have schemas,
such as OpenAPI, protobuf or JSON, which become rRETL pairs between the wire format and Rattle
types.

1. **One service at a time.** Each service becomes a module in one Rattle program. A network call
   becomes a function call, and API validation becomes contracts proved when the program is
   compiled. A moved service keeps its external API, so the services that have not moved can still
   call it.
2. **Shadow run and unit-by-unit cutover**, as in 10.1, with rollback that keeps changes.
3. **Merge the data.** The same entity often lives in several services, such as a customer in a CRM
   and in billing. rRETL pairs merge them into one type. Fields that only one service had, and
   values that differ between services, go into the residual. Disagreements become named
   conflicts instead of disappearing. mpedb's table-set maps already do this between databases, with the sync
   rules checked in Lean (section 2), so this step builds on work that exists.
4. **It can be undone.** The mapping is reversible, so a module can be split out as a service
   again.

What the merge gives:

- **Speed.** There are no network calls, no serialization and lower latency.
- **Transactions** across what used to be several services. Sagas and eventual consistency become
  ordinary transactions.
- **Proofs across services.** A rule that spans services, such as "the amount billed equals the
  amount ordered", can be proved in one program, where today it is only hoped for.
- **Deployment per module stays.** With the hot swap of sections 3-5, one module can be replaced
  live without touching the others. This answers a main reason for microservices: that each team
  can deploy on its own.

### 10.3 Caveats

- **The old side is tested, not proved.** Against an existing program or service there are tests,
  shadow runs and checks on all the data. The proofs start on the Rattle side. Rattle's formal x86
  model can run real programs, such as GCC, Python and nginx, so proofs about small, critical parts
  of old binaries are possible in principle. They are heavy, and not realistic for large programs.
- **Not every program fits.** The hardest are programs that lean on C libraries, GUIs, plugins or
  much dynamic code. C libraries need the C calling convention on the Rattle side (P4.1 in
  ARM64-MACOS.md).
- **Proofs are the bottleneck**, not translation. Proving all of a large program is a lot of work,
  so choose what to prove.
- **Fault isolation changes.** Today one service can crash without taking the others down. In one
  program, Rattle can prove the absence of memory errors and panics (`#[total]`), but memory, CPU
  and deadlocks still need limits, for example per module.
- **Scaling.** One process scales up within one machine. Scaling out means several copies with the
  units divided between them, and that has to be designed.
- **Languages and teams.** Services in other languages must be translated, and teams that each own
  a service today get a different way of working. That is often harder than the technical part.
- **Rattle itself is a research preview.** It is not maintained or security audited upstream.
  Moving production systems to it needs someone to own and maintain both the language and this
  port. That is the biggest practical question.

## 11. Open questions

- Shared structure between units: a unit that refers to another by key is fine, but data shared by
  address across units would have to become units of its own.
- Memory: both versions' code and the residuals are live at the same time until the migration is
  done.
- Timing: how many units per tick, and how a read barrier on a hot unit affects latency.
- Loading code into a running process on macOS needs memory that is both writable and executable
  (`MAP_JIT`) and code signing. Two processes sharing memory are the fallback.
