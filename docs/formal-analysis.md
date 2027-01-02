# What the formal report checks

The report contains several independent checks. Each result covers the named
predicate or structural property. The explorer's verdict covers the selected
model and search options. See [induction](formal-induction.md) for the
additional obligations that `danger check --prove` requires.

## Mailboxes and refinement

The local model compiler emits each receiver's ordering and copy counts.
It also emits the declared refinement map, abstract initial predicate and
action bodies. The local explorer tests the map initially and at each
explored transition, allowing stuttering. The static report describes the
mailbox declarations and refinement mappings. Neither the number of actions
nor a sample network can witness the behavior of a particular model.

## Execution graphs

The graph checker handles two scalar locations and two straight-line
processes with two operations each. The message-passing test rules out
reading the published flag while reading the initial data. The
store-buffering test rules out both loads observing their initial values.
The execution graph uses the declared initial values, changed store values
and orderings. The backend enumerates consistent graphs under its selected
memory model. Suggested orderings preserve the indicated test within
that graph model. Loops, indexed workers, expressions whose values the
adapter cannot determine and other shapes receive no graph verdict.

## Durability

A single straight-line writer can store literal values to durable booleans
and unsigned 8-, 16-, 32- or 64-bit words. The abstract storage model treats
calls to `persist()`, `persist_barrier()` and `fsync()` as flush markers.
That convention says nothing about whether a native helper really flushes
the device. A recovery block can make constant assignments with `store`.
A supported invariant tests equality or inequality against a literal, or
tests a boolean word directly. It can combine two tests with `&&` or `||`.

Between flushes any subset of pending writes can persist in program order.
For a given address, its last surviving write determines its value. The
checker tries the last flushed value and every pending value of each
referenced address. Distinct addresses can choose independently. Repeated
references to one address must see the same value. These choices include
every prefix, because a crash can drop all later writes. No prefix length
or write-count limit is needed.

In [CrashImages.antt](../proofs/src/CrashImages.antt), `one_word` and
`two_words` establish that these choices cover every possible crash
image for the predicate. The `replay` theorem treats recovery as either
preserving a word or overwriting it with a constant, and shows that applying
the same repair twice has the same result. The Rust lowering and the choice
of storage model remain assumptions. Run `proofs/check.sh` to check the
theorems.

### Storage specifications

[Journal](../examples/crash_epochs.dg) models a client acknowledgement that must
survive two power failures. Check the whole model, then force the variant to
acknowledge an unflushed write and replay the resulting three-step failure.

```sh
danger check examples/crash_epochs.dg --spec Journal --prove
danger sim examples/crash_epochs.dg --spec Journal --variant skip_fsync \
  --fault 1:write --fault 2:early_ack --fault 3:crash --write-trace lost.json
danger check examples/crash_epochs.dg --spec Journal --variant skip_fsync --trace lost.json
```

Inside a `spec`, declare at least one `durable` word and a positive bound
`crash epochs N;`. The model starts at epoch zero. Each word has a live
value and an independently persisted copy. For example, `durable data: u64 = 0;`
creates `disk_data` and the background action `persist_data`. This action can
save the live value whenever it differs from the persisted copy. Each action
is atomic, so only the last write to each word in that action is visible.
A final standalone `fsync();` saves all durable words in the same step, while `fsync(data);` or
`fsync(data, meta);` flushes only the listed durable words so data and metadata durability can be
separated. With `fsync failures N;`, the spec tracks `fsync_failures` across crashes and adds a
`<action>_fsync_fail` sibling for each flushing action or recovery step (up to `N` total failures),
leaving those persisted images unchanged and running an optional `else { ... }` handler. A failed
recovery flush retries without advancing `recovery_step`. It stands after a `;` or a
closed block (`if c { x = 1; } fsync();`), never inside a branch. A storage spec that breaks several
of these rules is told about each one, every rule with its line, in one error.
Use a separate action to expose a crash point before a flush.

The generated `crash` action increments `epoch`, sets `recovering`, restores
the durable words from their persisted copies and resets each `volatile`
word to its initializer. Ordinary `var` fields keep their values across
crashes. Use them for state outside the failed server, such as what the
client was told. Invariants apply immediately, including before recovery.
A second crash can occur while recovering, up to the total bound. Ordinary
actions pause until recovery finishes. Omitting the block gives a single
weakly fair `recovery` action that clears `recovering`.

The plain `recovery { ... }` block runs atomically. To model power loss
during repair, split the block into steps as in
[the redo log](../examples/redo_log.dg).

```dg
recovery {
    step { balance = if pending { 1 } else { balance }; fsync(); }
    step { pending = false; fsync(); }
}
```

Each step is a separate weakly fair action. They run in order as
`recovery`, `recovery_2`, `recovery_3` and so on. An individual step can
end with `fsync();`. Without a flush its writes can persist independently
before the next step. With two or more steps, `recovery_step` counts how
many steps have completed in the current attempt and the prefix
`recovery_` is reserved. Only the final step clears `recovering`.
Both completion and a new crash reset `recovery_step` to zero. Even
mid-repair, a crash consumes one of the original `N` epochs and reloads
the persisted words. Normal actions remain disabled until repair finishes.

An interrupted credit illustrates the risk. If the repair adds one to the
balance, a crash after the first flush leaves both the credit and its
pending record on disk. Replaying it adds a second credit. The safe version
restores the logged target value. Try both with

```sh
danger test examples/redo_log.dg
danger sim examples/redo_log.dg --spec Ledger --variant add_twice \
  --fault 1:request --fault 2:crash --fault 3:recovery \
  --fault 4:crash --fault 5:recovery --write-trace twice.json
danger check examples/redo_log.dg --spec Ledger --variant add_twice --trace twice.json
```

The `restart_safe` theorem in [CrashImages.antt](../proofs/src/CrashImages.antt)
proves that repeatedly interrupting an idempotent redo before or after
its payload flush preserves the final payload of one redo. This theorem
assumes the redo record stays pending. Each model still needs claims about
its own intermediate states, flush order and retirement of the record.

Storage words use `bool`, `u8`, `u16`, `u32`, `u64` or `usize` with plain
boolean or decimal literal initializers. The names `epoch`, `recovering`,
`crash`, `recovery`, `fsync` and the prefixes `disk_` and `persist_` are
reserved in storage specs. Read the generated state in guards and claims.
Action and recovery bodies cannot use the generated names, `let` or `return`.

The local checker, simulation and spec induction share the same generated
actions. [CrashImages.antt](../proofs/src/CrashImages.antt) proves in
`sync_cuts_history` that after a successful flush all earlier persistence
choices are irrelevant to the next crash image of a word. The Rust lowering
is trusted. This model assumes atomic words and successful flushes. It makes
no claim about a native filesystem, hardware, or crashes inside an action.

## Replaying an observed trace

`danger check model.dg --trace TRACE` replays a recorded sequence of
implementation transitions against the model, in the selected variant and
atomicity mode. The trace file is a JSON object: `description` and `mode`
("coarse" or "fine", which must match the run's `--fine`) are optional and
`steps` is required. Each step is an object whose `proc` names the process
that made the transition, either an index or a name such as `worker[0]`,
and whose optional `from` names the statement it moved from, in the
checker's location format, such as `"line 31: ack the insert"`.

The replay runs the same step relation the explorer searches, one recorded
transition at a time. It reports the first illegal transition — a move from
a statement the model does not have, a step the model refuses, a recorded
step that only branches, or an invariant the recorded run breaks — with
that transition's source location and the states before and after it. When
the observation ends while processes still have steps available, the replay
ends INCONCLUSIVE on purpose: the remaining transitions are badly missing
observations, so a replay of a partial trace is never a pass. A replay is
one recorded behavior; it explores no other schedule, so passing a trace is
not a proof of all executions.

`examples/quorum_ack.dg` and `examples/stale_generation.dg` are worked
examples with traces under `examples/traces/`: quorum ACK replay (a delayed
reply lands after the next insert was planned) and stale generation reuse
(a delayed release must not clear the takeover).

## Interpreting the rest of the report

The CLI analyzes the model files selected by the same package and module
options as the explorer. In JSON, `formal` contains ordinary analysis
findings and `proof` contains the explicit induction report. A formal
failure has no schedule verdict. In a batch, an unaffected module still
gets its own explorer result. The `--strict` flag promotes warnings to
failures.

* The permission check tracks full ownership of named mutexes in lexical
  lock scopes. It does not track Rust's reference lifetimes.
* The binary protocol check compares the order, direction and variant
  labels of two direct endpoint traces. Payload semantics, progress and
  asynchronous execution remain outside this structural check.
* The control-flow report counts unit-cost statements along alternative
  acyclic paths. The model supplies neither timing costs nor a probability
  distribution for retries.
* Names such as `secret` suggest inputs for a branch sensitivity warning.
  Its witness evaluates the declared comparison on two in-range inputs.
  The warning makes no claim that either value reaches the branch.
* Binding and contract diagnostics report matching declarations. A
  file-wide list of atomic orderings cannot establish correct lowering.
  An explicit `guarantees tv_NAME: x OP N == x OP N;` asks the
  built-in solver to prove a wrapping 64-bit identity under `--prove`. Both terms must use a supported
  operation and an in-range constant. Shifts must be less than 64.
