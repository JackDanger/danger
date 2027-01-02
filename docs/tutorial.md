# Danger tutorial

This tutorial reads five of the examples in `examples/` and runs the checker on each. It teaches
processes and shared atomics, invariants, leads-to properties and fairness, mailboxes and
machines, monitors, refinement of a TLA+-style spec, and memory orderings. Each section ends with
what a verdict from that section does and does not establish. Those statements follow
[power.md](power.md), which is the reference for what is proved, what is checked and what is
trusted.

Start with the [one-line install](installation.md) and `danger demo`.
To follow along outside a checkout, run these commands in an empty directory.

```sh
mkdir examples
for name in peterson alternating_bit mpmc_queue paxos termination; do
  danger example "$name" -o "examples/$name.dg"
done
```

In a checkout the files are already present. Use `./danger` in place of `danger`
to build and run the CLI from source. The examples below use the local checker.
The last section shows how to switch to the MIR explorer.

## How to read a verdict

`danger check FILE.dg` builds a model of the program and explores every reachable state of it,
breadth first. It ends with a line for each claim and one `RESULT` line:

| Result | Meaning | Exit status |
|---|---|---|
| `PASS` | Every claim is settled: each reachable state of the model was explored, and no invariant, assertion, overflow, deadlock, leak, refinement or liveness property failed. | 0 |
| `FAIL` | One did, and the output above it says which, then prints a shortest trace to it. | 1 |
| `INCOMPLETE` | The search stopped first, at `--max-states` or for want of memory. Nothing failed in what was explored. | 2 |
| `REFUSED` | The program uses an ordering weaker than `seqcst` in a way the checker cannot cover (section 5), or a step depends on something other than the state. | 3 |
| `error` | The input is invalid, or a tool is missing. Nothing was checked. | 4 |

A trace starts with the initial state. Each step then names the process that moved, the
statement it moved from, the statement it stopped at, and every variable that changed, as
`name: old -> new`. A liveness failure that loops forever marks where the loop starts.

**The model is bounded.** A `model { .. }` block in the file replaces `param` values for the
checker, so a queue of 1,024 slots and 2 million items is checked with 2 slots and 2 items. A
`PASS` covers every interleaving of that small instance, not every size. power.md calls this
"checked", as distinct from "proved".

## 1. Processes, invariants and leads-to: `peterson.dg`

Open [examples/peterson.dg](../examples/peterson.dg). It is Peterson's mutual exclusion for two
threads.

```
shared flag: [bool; 2] = [false, false];
shared turn: usize = 0;

proc worker[i in 0..2] {
    ...
        store flag[i] = true;
        store turn = 1 - i;
        loop {
            if !load flag[1 - i] { break; }
            if load turn == i { break; }
        }
        label cs;
        store flag[i] = false;
    ...
}
```

- **`shared`** declares state that processes share. A scalar such as `bool` or `usize` is an
  atomic, and it is read and written only with `load`, `store`, `swap`, `fetch`, `cas` and
  `cas_weak`. The compiler refuses any other access to it.
- **`proc worker[i in 0..2]`** is a set of two processes, each a thread natively. `i` is its index.
- **Interleaving is written.** Another process can run only at an atomic operation, a `lock`, a
  `receive` or a `label`. The code between two of them is one step of the model, which is what
  keeps the state space small.
- **`label cs;`** names a point in the code. A predicate asks whether a process is there with
  `worker[0].at(cs)`.

The properties sit after the code:

```
invariant mutual_exclusion: !(worker[0].at(cs) && worker[1].at(cs));

property no_starvation for i in 0..2: worker[i].at(idle) leads_to worker[i].at(cs);
```

- **An `invariant`** must hold in every reachable state.
- **`P leads_to Q`** says that whenever `P` holds, `Q` holds then or later. `for i in 0..2` makes
  one property per worker.
- **Fairness.** A leads-to property needs an assumption about scheduling, or a process that never
  runs again would break it. By default each process is weakly fair: one that can always move
  eventually does. The checker prints the fairness it assumed with every run that checks
  liveness. A process declared `unfair` gets none.

The bug is behind a `variant`. A variant is a `bool` that is `false` unless you select it:

```
danger check examples/peterson.dg --variant bug
danger check examples/peterson.dg
```

The first fails `mutual_exclusion`, and its trace shows one worker giving the turn away before it
raises its flag. The second passes, and its output says `no_starvation` holds for each worker.

The file ends with its expected verdicts:

```
expect [] => pass;
expect [] => proved mutual_exclusion for every size;
expect [bug] => violates mutual_exclusion;
```

`danger test examples/peterson.dg` runs each `expect` line and compares. A `proved` line asks for a proof
and runs once. Each other line runs twice:
in the default mode, where sends and unlocks join the step before them, and with `--fine`, where
each is its own step. The two must agree. That agreement is the cross-check of the reduction the
default mode relies on; the reduction itself is proved in `proofs/src/Reduction.antt`.

`danger run examples/peterson.dg` builds the same file as a native program and runs it on two
threads, with `ROUNDS` at its native value.

**What a pass here means.** Every interleaving of the two workers, with `ROUNDS = 0` (looping
forever), keeps them out of the critical section together, and each weakly fair run lets each
worker in. The liveness half relies on facts power.md lists as proved over coarse steps, and on
one it lists as trusted: that the checkers split a step at a lock acquire when they judge
liveness. This program has no locks.

## 2. Mailboxes, aux state and liveness: `termination.dg`

Open [examples/termination.dg](../examples/termination.dg). It is Safra's termination detection:
nodes send each other work, and a token travels a ring to find out when all are idle.

```
enum Msg {
    Work,
    Token { sum: i64, black: bool },
}

proc node[i in 0..N] daemon mailbox<Msg> {
    let mut active = true;
    ...
                        send to node[choose(0..N)]: Msg::Work;
    ...
            receive {
                Msg::Work => { .. }
                Msg::Token { sum, black: token_black } => { .. }
            }
```

- **`mailbox<Msg>`** gives each process a typed mailbox. `send to node[k]: m;` moves `m` into it,
  and the compiler checks that `m`'s type is the receiver's. Messages arrive in order per sender.
  Derive `Clone, Copy` for a message that may stay unread: any other must be received, or `leak` breaks
  ([message types](syntax.md#selective-receive)).
- **`receive { .. }`** waits for a message that one of its arms matches. Arms can have guards
  (`if ..`) and an `else` arm that runs on timeout.
- **`daemon`** marks a process that may wait forever. Without it, a process blocked at the end of
  a run is a `DEADLOCK`.
- **`choose { work => .. rest => .. }`** and **`choose(0..N)`** are nondeterminism. The checker
  explores every branch and every value; a native run picks one at random.
- **`aux`** state and code exist only in the model. `aux in_flight: u64 = 0;` counts messages in
  flight, and `aux { in_flight += 1; }` updates it. Native builds erase both, and the compiler
  refuses `aux` code that writes real state or that real code reads.

The properties:

```
invariant no_false_alarm: !terminated || (forall n in node { !n.active } && in_flight == 0);

property detected: forall n in node { !n.active } && in_flight == 0 leads_to terminated;
```

A predicate may read `shared` and `aux` state and each process's own variables declared at the
top of its body, here `n.active` for each node. `forall` and `exists` range over a process set. It asks
about messages with `sent`, `received` and `waiting`, as the lemmas of this file do
([claims about messages](syntax.md#claims-about-messages)).

```
danger check examples/termination.dg --variant no_blacken
danger check examples/termination.dg --variant never_whiten
danger check examples/termination.dg --variant unsigned_counter
danger check examples/termination.dg
```

- **`no_blacken`** breaks the invariant: termination is announced while a node still works.
- **`never_whiten`** breaks the liveness property. The trace is a lasso: a prefix, then a cycle
  marked as repeating forever, in which the token circles and termination is never detected.
- **`unsigned_counter`** ends in `OVERFLOW`: a node that receives work before it sends any takes
  a `u64` below zero. A model step that overflows fails, whatever the build mode. A
  `danger build --release` binary would wrap there silently, as `rustc -O`'s does.
- **With no variant,** both properties hold.

**Fairness for mailboxes.** Weak fairness per process is not enough here. A node could keep taking
the token while a work message waits behind it, which is weakly fair and never detects
termination. The checker treats receiving from each sender as strongly fair, as a FIFO network
is, and prints that assumption.

**What a pass here means.** For `N = 3` nodes and the `model` block's `WORK = 2`, every
interleaving and every choice is safe, and every run that is fair in those two ways detects
termination. power.md lists one trusted assumption for mailboxes: a send never blocks. Natively,
a mailbox has no bound, so a receiver that falls behind uses memory without limit.

## 3. Machines, lossy links and monitors: `alternating_bit.dg`

Open [examples/alternating_bit.dg](../examples/alternating_bit.dg): reliable delivery over links
that lose and duplicate messages.

```
proc sender mailbox<Msg>(lossy, duplicating) { .. }

machine receiver daemon mailbox<Msg>(lossy, duplicating) {
    start state ExpectZero {
        on Msg::Data { bit: 0, value } => {
            aux { announce(Delivery::Delivered(value)); }
            send to sender: Msg::Ack { bit: 0 };
            goto ExpectOne;
        }
        ...
    }
    state ExpectOne { .. }
}
```

- **`lossy, duplicating`** makes the checker explore, for every send to that mailbox, delivering
  no copy, one, or two.
- **A `machine`** is a P-style state machine: each `state` has `on` handlers, and `goto` picks the
  next state. It is a `proc` underneath.
- **A `monitor`** observes events and checks them with ordinary `assert!`s:

```
monitor ExactlyOnceInOrder observes Delivery {
    var next: u64 = 0;
    start state Watching {
        on Delivery::Delivered(value) => {
            assert!(value == next, "delivered item {value} when item {next} was due");
            next += 1;
        }
    }
}
```

  `announce(e)` in `aux` code sends `e` to every monitor that observes its type. Monitors are
  model-only, like all `aux` code.

```
danger check examples/alternating_bit.dg --variant ignore_bit
danger check examples/alternating_bit.dg --variant any_ack
```

Both end in `ASSERTION FAILED`, with the monitor's or the sender's message and a trace. In
`any_ack`, a late duplicate of one item's acknowledgement is taken for the next item's, and that
item is lost. The file states those verdicts as `expect [any_ack] => assertion;`.

**What a pass here means.** With 3 items and 1 retry, every loss and duplicate of every message,
in every order, delivers each item exactly once and in order.

## 4. Specs and refinement: `paxos.dg`

Open [examples/paxos.dg](../examples/paxos.dg): single-decree Paxos with 3 acceptors and 2
proposers that time out and retry. The safety specification is TLA+'s `Consensus`, written in the
file:

```
spec Consensus {
    var chosen: BTreeSet<u64> = BTreeSet::new();

    fair action decide(v in (0..PROPOSERS).map(own_value)) when chosen.is_empty() {
        chosen.insert(v);
    }

    invariant at_most_one: chosen.len() <= 1;
    property decides: eventually !chosen.is_empty();
}

refines Consensus {
    chosen: chosen.clone(),
}
```

- **A `spec`** is an abstract state machine: variables, and actions with guards (`when`).
- **`refines Consensus { .. }`** maps the program's state onto the spec's, here the `aux` set of
  chosen values. On every transition of the program the checker requires the mapped state either
  to stay the same or to take one of the spec's actions. A step that does neither is a
  `REFINEMENT VIOLATED`, with the mapped states before and after.
- **`danger check examples/paxos.dg --spec Consensus`** explores the spec on its own, as TLC would
  explore a TLA+ module, and checks its own invariant and property.
- **`mailbox<Request, reply Reply>`** lets a handler answer whoever sent the message: `from
  proposer` binds a `Pid<Reply>`, and `send to proposer: ..` replies.
- **`ensures monotone { promised.old ≤ promised.new }`** on a handler is a contract. The prototype
  checks it as a model assertion at the handler's exit.

```
danger check examples/paxos.dg --variant first_promise
danger test examples/paxos.dg --quick
```

`first_promise` adopts the first promised value instead of the highest-ballot one, and breaks
`agreement` only after three ballots, a minority acceptance and a particular promise order. The
correct version's exhaustive pass is marked `#[slow]`, and `--quick` skips it: it explores
millions of states in each atomicity mode, which takes minutes.

**What a pass here means.** With 3 acceptors, 2 proposers and the `model` block's rounds, every
interleaving and every timeout refines `Consensus`. power.md marks refinement as checked within
the model. `danger prove examples/paxos.dg` proves `agreement` for every number of rounds, still with 3
acceptors and 2 proposers. The lemmas of the file are that proof, and each names after `by` what it
rests on.

## 5. Memory orderings: `mpmc_queue.dg`

Open [examples/mpmc_queue.dg](../examples/mpmc_queue.dg): Vyukov's bounded queue, the algorithm
under crossbeam's `ArrayQueue`.

```
store@relaxed slot[slot_of(pos)] = value;
store sequence[slot_of(pos)] = pos + 1;
...
let value = load@relaxed slot[slot_of(pos)];
```

- **Orderings.** An operation takes one of five: `@relaxed`, `@acquire`, `@release`, `@acqrel` or
  `@seqcst`. With none, it is `seqcst`. The compiler refuses the combinations that mean nothing,
  such as a `release` load.
- **How the checker covers them.** It explores sequentially consistent interleavings only. That is
  sound for a program whose weak accesses never race: if every race in every explored execution
  is between two `seqcst` accesses, RC11's DRF-SC theorem says the program has no other
  behaviors. Here the payload slots are `relaxed`, and every write to a slot is ordered before its
  read by the `seqcst` store and load of `sequence`, so the program is robust and the checker
  says so.
- **When it cannot.** If a weak access races, the checker prints `NOT ROBUST`, both accesses and a
  trace to the race, and refuses with `REFUSED` instead of a verdict. Try it: change the
  publishing `store sequence[slot_of(pos)] = pos + 1;` in the `else` branch to `store@release`,
  and check with `--variant crossbeam_fix`. It suggests a stronger ordering on one of
  the two accesses, or `#[model(havoc)]` on a location such as a statistics counter, whose loads
  then return any value ever stored there.
- **The test is stricter than it must be.** DRF-SC is sufficient for robustness, not necessary,
  so the checker refuses some programs that are robust, such as a `release` store waited on with
  `load@acquire .. until`.

The queue also shows two more property forms:

```
transition positions_only_advance: old.enqueue_pos <= enqueue_pos && old.dequeue_pos <= dequeue_pos;

property consumer_finishes: always eventually consumer[0].done();
```

A `transition` relates the state before and after every step. `always eventually P` is
`true leads_to P`.

```
danger check examples/mpmc_queue.dg
danger check examples/mpmc_queue.dg --variant crossbeam_fix
danger check examples/mpmc_queue.dg --variant crossbeam_fix --variant publish_first
```

The published algorithm fails: `try_dequeue` reports the queue empty while an enqueue that had
already returned is waiting behind an unfinished one. Crossbeam's fix passes. Publishing the
sequence number before the item lets a consumer read a torn slot.

**What the native build does with orderings.** `danger build` with `rustc` emits each ordering as
Rust's. The Rattle backends run `relaxed` as acquire and release. The LLVM backend does too: on
x86-64 that costs nothing, and on AArch64 a relaxed load becomes `ldar` or `ldapr` and a relaxed
store `stlr`, because a plain `ldr` or `str` would allow behaviors the checker's model forbids
(power.md, "No speed lost"). A native run on x86-64 cannot show a weak-memory bug; only the checker
explores those, and `danger test` says so for every program that uses a weak ordering.

**What a pass here means.** Every sequentially consistent interleaving of the small queue is
correct, and the robustness test found no weak race in any of them. Two facts this rests on are
trusted, not proved: that the prototype's step semantics is an instance of RC11, and RC11's
DRF-SC theorem, which is cited.

## What is proved, checked and trusted

power.md is the full account. In short:

- **Proved** (by AnTT, in `proofs/`, in CI): the reduction from fine to coarse steps; that
  finishing a partial step keeps a sticky error; that left movers invisible to properties keep
  finite leads-to, refinement, `model` constraints and lasso verdicts; that sends and unlocks are
  left movers; the memory-ordering facts about acquire loads and stronger orderings; that the
  prototype's partial happens-before tracking reports every race the full relation has.
- **Checked within the model:** every invariant, assertion, deadlock, leak, temporal property and
  refinement, for the sizes in the `model` block. A `PASS` says nothing about larger sizes.
- **Trusted:** both explorers themselves; that the checkers split a step at a lock acquire when
  judging liveness; that sends never block (native mailboxes have no bound);
  that the step semantics is an instance of RC11, and RC11's DRF-SC theorem; and, for LLVM
  builds, mir-llvm's lowering, LLVM, lld and the C runtime.
- **A release verdict** (`danger build --release` with `rattle`, `rattle-o3` or `llvm` on x86-64)
  is a different guarantee: Rattle proves the emitted program memory-safe against its proved
  standard library. It says nothing about the properties above, and the program may still panic
  or loop.

## Explore MIR with the fork

The local checker lowers a standalone Danger model to Rust. The [Danger fork](rattle-fork.md)
can explore the compiler's MIR, including modules attached to a Cargo crate. It needs a Rattle
toolchain: run `danger toolchain install` on Apple Silicon macOS or x86-64 Linux, or
[set up a build host](backends.md#build-from-another-machine). Then try this small failing case.

```sh
danger doctor --backend rattle
danger check examples/peterson.dg --explorer mir --variant bug --max-states 5000
```

The bug violates mutual exclusion. The working variant has a much larger state space.
If a run reaches its bound, `INCOMPLETE` gives no verdict. See the [MIR guide](explorer.md)
for search options, assumptions and current limitations.
