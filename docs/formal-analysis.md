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
  An explicit `guarantees tv_NAME: x OP N == x OP N;` asks Z3 for a
  wrapping 64-bit identity under `--prove`. Both terms must use a supported
  operation and an in-range constant. Shifts must be less than 64.
