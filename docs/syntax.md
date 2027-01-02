> **Superseded by [v3](syntax-v3.md)**, which `danger` implements. This page describes v2; its claims about messages still apply.

# Danger's surface syntax

Danger is Rattle plus a small set of items and statements for concurrency and specification.
Everything else is Rattle, unchanged: expressions, types, traits, generics, closures, `requires` and
`ensures` contracts, and macros. (The prototype hands that part to rustc, which accepts the same
text.) This page is the reference for what the prototype implements. Fable's review of the first
draft is in [the review](archive/syntax-review.md); [what came of it](#decisions-from-the-review) is
at the end.

## Principles

1. **Each Danger construct starts with its own keyword,** so a parser that never backtracks decides
   with one token of lookahead. At item level the keywords are contextual: `spec` or `monitor` is
   a keyword only when a name follows, so Rattle code that uses them as names still compiles.
   Inside a `proc`, `machine`, `spec` or `monitor` they are reserved. In the Rattle fork, these
   productions extend Rattle's proved grammar and are proved with it; they are not a text pre-pass.
2. **Interleaving is visible.** A statement that can let another process run is one of: `load`
   (including `load .. until`), `store`, a read-modify-write, `lock`, `receive`, `send`, `start` and
   `label`. Nothing else interleaves. The compiler places step boundaries; nobody writes them.
3. **Anchoring is positional.** Local code, `ghost` code, `announce` and the release at the end of a
   `lock` belong to the step of the nearest interleaving statement before them, so the step's
   shared effect is a single operation. Code behind a release starts a step of its own wherever
   [somebody can tell](#when-claims-are-judged). Where an observation happens is fixed by its place in the
   source, and an edit elsewhere in the program cannot move it.
4. **Specifications use the same expressions as code.** An invariant is a `bool` expression over
   the program's state. Temporal operators appear only at the top of a `property`. Abstract
   specifications are transition systems written as guarded actions, as in TLA+, not predicates
   over pairs of states.
5. **One file is the whole experiment.** The model's sizes, the variants that inject bugs, and the
   verdict expected of each live in the source, and `danger test` re-checks every claim the file
   makes.
6. **No syntax the checker ignores.** A construct is in the grammar only once the checker gives it
   its meaning. The [reserved](#reserved-for-later) list holds the rest.

## Items

| Item | Meaning |
|---|---|
| `shared NAME: T = INIT;` | State shared between processes: an atomic-capable primitive, an array of them, or `Mutex<T>` |
| `ghost NAME: T = INIT;` | State that exists only in the model |
| `proc NAME[i in LO..HI] MODIFIERS { BODY }` | A set of processes indexed by `i` (`proc NAME { .. }` for one) |
| `machine NAME[i in LO..HI] MODIFIERS { .. }` | A P-style state machine |
| `invariant NAME: EXPR;` | Holds in every reachable state |
| `invariant [VARIANT, !VARIANT] NAME: EXPR;` | The same, claimed only while the first variant is on and the second off. A `transition`, and an `invariant` inside a `spec`, take brackets too |
| `lemma NAME: EXPR;` | A helper invariant: `danger prove` proves it, and proves the other claims with its help |
| `lemma NAME by A, B: EXPR;` | The same, proved from these claims alone, or from no other for `by ()`. An `invariant` and a `transition` take `by` too. See [Induction](formal-induction.md) |
| `transition NAME: EXPR;` | Holds across every step: bare names are the state after the step, `old.NAME` the state before |
| `property NAME [for i in DOMAIN]: TEMPORAL;` | A liveness property, one instance per `i` with `for` |
| `spec NAME { .. }` | An abstract transition system, TLA+-style |
| `refines NAME { VAR: EXPR, .. }` | A refinement mapping from the program's state to the spec's |
| `refines NAME from SPEC { VAR: EXPR, .. }` | A refinement mapping from one spec's state to another's, checked with `--spec SPEC` |
| `monitor NAME observes TYPE { .. }` | A P-style specification machine, fed by `announce` |
| `model [NAME] { CONST = EXPR; .. }` | Constants for checking; the unnamed block is the default, `--model NAME` picks another |
| `accept CLAIM: "REASON";` | Lives with not knowing whether [a claim](claims.md#accepting-a-gap) holds. The reason is a plain string without escapes. An unknown claim, a second acceptance of the same claim and an acceptance of a settled claim are errors. |
| `expect [FEATURES] [model NAME] => VERDICT;` | A claim that `danger test` checks. Supports `#[slow]` and `#[expect_local(VERDICT)]`. |

Constants are ordinary `const` items holding the native build's values, which a `model` block
overrides in the model build only. `#[model]` and `#[native]` keep an item, `proc` or `machine` in
one build, for helpers that differ in whole. Bug variants are Cargo-style features, read with
`cfg!(feature = "..")` and `#[cfg(feature = "..")]`.

An atomic `static` of the file counts as `shared` state if each use is a `load`, `store`, `swap`, `fetch_and`,
`fetch_or`, `fetch_xor` or `compare_exchange` with a written ordering, so `M.store(1, SeqCst)` is
`store M = 1`. `fetch_add` wraps where `fetch M += 1` stops, so declare a counter `shared`.
Any other `static` may only hold a value that nobody can change. `danger check` and `danger prove` refuse a
model whose Rust code has a `static mut`, a thread-local value or a `static` of another type than those
known to be fixed, such as a `Mutex`, since they see only `shared`, `aux` and local state.
Files, the environment, a dependency's own statics and what a leaked or raw pointer leads to are state
too. After its search `danger check` takes some steps again, a few for each place in the
program, and ends in `REFUSED` with `HIDDEN STATE` if one does not end as it did before.
This finds a counter in a file or a clock. It misses what a rare step alone reads, and a write of the
same value each time if the checker takes it before the step that reads it, so a `PASS` does not show
that a model has no such state. Declare what changes `shared`.

**Process modifiers**
- `daemon`: may block forever, and doesn't count as unfinished.
- `unfair`: no fairness. The process may stop moving at any time.
- `strong`: strong fairness. If it is enabled infinitely often, it moves infinitely often.
- `mailbox(unordered, lossy, duplicating)`: any combination of these disciplines:
  - **default:** FIFO per sender, and messages from different senders interleave in any order;
  - `unordered`: a bag;
  - `lossy`: every message sent to the process may be dropped;
  - `duplicating`: every message may arrive twice.

  These belong to the receiver, because that is where a network's behavior is observed. The
  native build delivers reliably, which is one of the behaviors the model allows.

A `#[path = "h.dg"] mod h;` helper may declare `param`, `variant`, `shape`, `codes`, `names` and
`record` items too. They are the program's, as if they stood in this file, and the helper's
functions see them.

### Items of another file

`use decisions::{next, room};` takes functions, constants and types from `decisions.dg`, with
everything that they need. `use decisions::*;` takes all its functions, constants, types, `record`s,
`codes` and `names`. In a package, write `use super::decisions::{next, room};`, which is also valid
Rust for the build. `check`, `prove`, `audit` and `.proof` files then judge the functions as they are
in that file now, so claims about code that ships can live in a file of their own. A function that
works on the shared state of its file stays there.

A `use` also names the Danger items of a file: `param`, `variant`, `spec`, `record`, `codes`, `names`
and `shape`. Each comes with all it mentions, so `use table::Table;` brings the spec with the params,
variants, constants and helpers it reads:

```dg
use table::Table;               // spec Table, its params ROWS and MV, its variants, its helpers
use ne_pin::{begin, turn, done};

proc insert { lock e = env { e.w = begin(e.w, ne_pin::PROC_INSERT); } }
#[linearizable(insert => insert_r0)]
refines Table { .. }
model { ROWS = 3; }             // an imported param is this file's to set
expect [table::no_own_install] => violates Table;   // and an imported variant is this file's to select
```

- **Where a module is.** `use a::b::m::{..}` reads `a/b/m.dg`. It is looked up beside the file, and
  then in each folder above it, up to the first folder that holds a `.git`. The nearest one wins, so
  a model in `part/` can use `ne_pin.dg` one folder up without a link.
- **`m::NAME`** anywhere in the file names `NAME` of the used module `m`, and imports it: a constant,
  a code (`ne_pin::K_READ`, of `codes K`), a function or a variant in an `expect`.
- **Clashes.** An imported constant, static or function whose name another item of this file has (or
  one imported from another module) is renamed, and `m::NAME` names it. Two items written alike are
  one, as two `variant v;` are. A param, variant, spec, type or `codes` that clashes is refused.
- **What stays.** Processes, shared state, claims, `refines` and `expect` lines stay in their file:
  they are its tests. `danger test` of the importer checks an imported spec by itself too.
- **Variants.** An imported variant is this file's: `--variant v` and `expect [v]` select it, and the
  imported helpers and spec read the setting. One that no `expect` of this file names is accepted
  here, with `accept v: "imported from table.dg, whose expects run it";`, because its own file's
  expects run it.
- A `param` that a function reads is the `param` of the file that makes the claims.

A `mod NAME { .. }` sees the params, variants and shapes of its file as the file's top-level
functions do: Danger imports each that its body names with `use super::{..};`.

## Statements in a process

| Statement | Interleaves | Meaning |
|---|---|---|
| `let x: T = load S;` / `load S[i]` | yes | |
| `let x: T = load S until \|v\| COND;` | yes | Waits until `COND` holds of the loaded value `v`, which becomes `x`. In the model the process is disabled until then, so a wait adds no states. Natively it spins, then yields, so no wake-up can be lost. |
| `store S = e;` | yes | |
| `let ok: bool = cas S, old, new;`, `fetch_add`, `fetch_sub`, `fetch_or`, `fetch_and`, `swap` | yes | |
| `lock M [until COND] { .. }` | yes, and its release ends a step unless [nobody can tell](#when-claims-are-judged) | `M` names the data inside. With `until`, it waits until the lock is free and `COND` holds, which is a condition variable. Natively every unlock wakes the waiters. Leaving the body by `break`, `continue`, `return` or `?` releases the lock. |
| `receive { ARMS }` | yes | A selective receive ([below](#selective-receive)) |
| `send to TARGET: EXPR;` | yes, unless [nobody can tell](#when-claims-are-judged) | `TARGET` is `node[k]` (a member of a process set), `coordinator` (the only process of an unindexed set), or any `Pid` expression |
| `let x: T = choose LO..HI;` | no | Every value is explored |
| `choose { NAME => { .. } NAME => { .. } .. }` | no | Every branch is explored. The choice commits, so a branch that then blocks stays blocked. |
| `announce EXPR;` | no | Feeds every `monitor` that observes `EXPR`'s type |
| `ghost { .. }` / `ghost let x: T = e;` | no | Erased natively; may read real state, never write it |
| `assert e;` | no | |
| `label NAME;` | yes | Names a point for `proc[i].at(NAME)`. A claim can also name a point by the statement that comes next, as in `proc[i].at("store x = 1")`, or `.at("store x = 1", 2)` for the second of several alike |
| `if`, `while`, `loop`, `for x: T in LO..HI`, `match`, `break`, `continue`, `return`, any Rattle statement | | |

**Interleaving and model state**
- `me` is the running process's `Pid`. Its index in its set is the name between the brackets.
- A `let` whose scope contains an interleaving point needs a type, because the variable becomes
  part of the model state.
- `match` and `if let` may not contain an interleaving point. Compute a value, then branch with
  `if`, or use `receive`.

### Selective receive

```danger
receive {
    Msg::Promise { ballot: b, accepted } if b == ballot => { promises += 1; }
    Msg::Accepted { ballot } from acceptor => { acks.insert(acceptor); }
    Msg::Promise { .. } | Msg::Accepted { .. } => {}
    defer Msg::Prepare { .. };
    else after(Duration::from_millis(50)) => { gave_up = true; }
}
```

**Arms and which message is taken**
- **Arm syntax:** each arm is a pattern, an optional `from NAME` (binds the sender's `Pid`) and an
  optional `if GUARD`. Guards must not have side effects.
- **Which message:** from each sender's queue the receive considers the first message that no
  `defer` pattern matches. It takes one of those, from any sender.
- **Deferred messages** stay queued, as with P's `defer`.
- **Unhandled messages:** taking a message that no arm handles is a failure, reported like an
  assertion, as P reports an unhandled event. To drop messages, write an arm that does nothing.

**Blocking and timeouts**
- The process is disabled while no message can be taken.
- An `else` arm is the timeout: it is always enabled in the model. Natively it fires after
  20 ms, or after `after(DURATION)`, with nothing to take.

**Arm bodies**
- Arm bodies may contain interleaving statements and may leave the loop around them.
- A pattern's bindings are immutable, and stay bound across the arm's steps.
- `from` is rejected on an `unordered` mailbox, which does not keep senders.

### P-style machines

```danger
machine receiver daemon mailbox(lossy, duplicating) {
    var delivered: u64 = 0;

    start state ExpectZero {
        entry { log!("waiting for bit 0"); }
        on Msg::Data { bit: 0, value } => {
            announce Delivery::Delivered(value);
            send Msg::Ack { bit: 0 } to sender;
            goto ExpectOne;
        }
        on Msg::Data { bit: _, .. } => { send Msg::Ack { bit: 1 } to sender; }
    }
    state ExpectOne { .. }
    state Done { }
}
```

**Structure**
- A machine has `var`s, which are typed locals, and states. Exactly one state is the `start`.
- **A state contains:**
  - an optional `entry` block, which runs on each arrival;
  - `on` handlers, which are receive arms;
  - `defer` declarations;
  - an optional `else` timeout.
- **`goto`:**
  - `goto STATE;` ends its block, and takes effect when the handler finishes; a later arrival runs
    the target's `entry` again.
  - A handler without `goto` stays in its state.
- A state with no handlers is final: the machine stops when it arrives there.
- The rules for unhandled and deferred messages are those of `receive`.

A machine is exactly a `proc` that loops over a `receive` per state, so it adds no semantics of
its own to check.

## Properties

**What a predicate sees**
- `invariant` and `property` see every `shared` and `ghost` global by name.
- They also see each process set as a slice of its processes' locals: `node[0].active`,
  `worker[1].at(cs)`, `consumer[0].done()`, and `node[1].started()`, which holds once the process has
  taken its first step. `at(cs)` is checked at compile time, so a misspelled
  label is an error. A `proc` without an index is one process, so `consumer.pos` and
  `consumer.done()` mean `consumer[0].pos` and `consumer[0].done()`. A set that has an index needs it
  even with one member.
- They can ask [which messages were sent](#claims-about-messages), received or still wait.
- A `transition` sees only `shared` and `ghost` state, because a process's locals change at a
  granularity that depends on the atomicity mode, and the two modes must agree.

```danger
invariant quiet: forall n in node { !n.active } && in_flight == 0;
invariant someone_black: exists k in 0..N { node[k].black };
transition positions_only_advance: old.enqueue_pos <= enqueue_pos;
```

`forall x in D { BODY }` and `exists` are sugar for `D.into_iter().all(|x| BODY)` and `any`. The
braces give the body a visible extent.

| `property` form | TLA+ | Checked as |
|---|---|---|
| `P leads_to Q` | `P ~> Q` | No fair behavior reaches `P` and then avoids `Q` forever |
| `always eventually P` | `[]<>P` | `true ~> P` |
| `eventually P` | `<>P` | From the initial state, every fair behavior reaches `P` |
| `eventually always P` | `<>[]P` | No fair behavior leaves `P` again and again |
| any of the first three, then `within K` | | It holds, and every behavior gets there in at most `K` steps |

`property starvation_free for i in 0..2: worker[i].at(idle) leads_to worker[i].at(cs);` checks one
instance per index, named `starvation_free[i]`.

`property retired: released leads_to retired within 6;` counts the steps of all processes, and assumes no
fairness for the count: if another process can go round a loop meanwhile, no `K` is enough. A step is one
line of a trace, as with `--fine`: an access of shared state, a `lock`, an unlock, a `send`, a `receive` or a
`start`, and one for each process to come to its first of these. `danger check` uses these small steps for the
whole file, so that no other claim changes the count, and names the most that a run needs. `K` is made of
literals, `param`s and `const`s. `danger prove` proves it for runs of every length: see
[Bounds on steps](formal-induction.md#bounds-on-steps).

**Fairness**

Fairness is part of the program's semantics, not a property.
- **By default,** every process is weakly fair: a process that stays enabled eventually moves.
- **Exceptions:** `unfair` processes get no fairness, and `strong` ones get strong fairness.
- **Receives:** receiving from each sender is strongly fair, so a message cannot be overtaken
  forever.
- **Stuttering:** a behavior may stop forever in a state where only processes without fairness
  can move.

Every liveness verdict prints these assumptions.

### Claims about messages

An invariant, a lemma or a property can speak of the messages of a run.

```danger
invariant told: forall p in participant { p.state != Phase::Committed || sent(Msg::Commit to participant) };
invariant own: forall Msg::Vote { from: name, .. } from participant[p] in sent { name == p };
invariant one: waiting(Msg::Vote { yes: true, .. } to coordinator) <= 1;
```

- `sent(M)` is true once a `send` of such a message has run, even if the network then lost it.
- `received(M)` is true once some process has taken such a message.
- `waiting(M)` is how many such messages sit in mailboxes now. Each copy counts.
- `M` is a message, then optionally `from PROC` and `to PROC`. Each field is an expression to
  compare with. `..`, a field `_`, a variant without its fields, a missing `from` or `to`, and a
  process set without an index each stand for anything.
- `behind(K, L)` is true while a message of kind `K` waits behind one of kind `L` from the same sender
  to the same receiver. Both are variants of one message type, written without fields, and `from` and
  `to` follow `L`: `!behind(Msg::Data, Msg::End from reader[k] to writer)`. An `unordered` mailbox has no
  order to ask for.
- `forall M in sent { BODY }`, and `exists`, or `in received` or `in waiting`, go through every such
  message. Here `M` is a pattern, as in a `receive` arm, and `from voter[k]` binds `k`.
- An `unordered` mailbox forgets who sent a message, so `received` and `waiting` refuse `from` for
  it. `sent` accepts it, and so does a [saved fact](formal-induction.md#saved-facts), since the prover
  knows the sender.

The explorer keeps the messages that `sent` and `received` ask about in each state, which can add
states. A `waiting` adds none.

### When claims are judged

A claim is judged at the start and after each step. A step runs from one interleaving statement up
to the next, so these moments are the ones another process could act in:

- **Shared words, locks, receives and labels:** each `load`, `store`, read-modify-write, `lock`,
  `receive` and `label` starts a step. A claim is judged just before it, and once more when the code
  after it has run.
- **Locals and `aux` code** belong to the step before them. After `store x = 1; k = 1;` no claim is
  judged while `x` is 1 and `k` still old. No other process can see that moment. Write `label NAME;`
  between the two for a claim to be judged there.
- **Sends** start a step like a `store`, and so does `start`. The checker joins one to the step before
  it only where nobody can tell: no claim, lemma or property of the file speaks of messages, and the
  code from there to the next step touches nothing but locals that no claim and no other process's
  `aux` code reads. A message that arrives early only adds to what the others can do, because a
  receive may take any sender's message or time out.
- **Stopping after a send:** where a claim speaks of messages and the code after a `send` could panic or
  overflow, that code is a step too, so a message counts as sent even if its sender stops right after.
- **An `unfair` process** may stop before a send or a release. Where a `property` is checked, each of these is a
  step of its own there.
- **The end of a `lock`** ends a step, however the body is left: another process may take the lock at
  once, before the code behind it runs. What the body did after its last interleaving statement
  belongs to the step of the release, so a region without one inside is one step. The code behind
  the release stays in that step only where nobody can tell: it cannot panic, and it
  touches nothing but locals that no claim reads. Two releases in a row are one.
- **`aux` code behind a `lock` block** is no part of the block's step. To count what the block does, write the
  `aux` inside it. `danger check` warns where a claim reads both the lock and what such code changes.
- **Unbounded `aux` counters:** declare `aux name: Int = 0;` (or `aux let`) for an arbitrary-precision
  signed counter that never overflows in `danger check` or `danger prove` (and is erased in native builds).
  `Int` is for `aux` state only; `shared` and `param` reject it. Mix with primitive integers via `as Int` or
  direct arithmetic/comparisons (`ios + C * (*buf) <= (C + 1) * acked`).
- **A caught panic** is no step: what comes before it, its message and the code that catches it stay in one.
- **The end of a process** is no step: `done()` holds once the process's last step is over.

### Requirements

`covers "ID", ..` after the name of a claim links it to requirements: `invariant own_view covers
"R-C6": ..;`. `danger coverage --requirements FILE.md` lists them (see [cli.md](cli.md#requirements)).

### Components

A set of processes and the words they share can be proved once in a file of its own, with `assume`
and `guarantee` at its boundary, and used by a larger model in place of its steps: `component gate
from "gate_component.dg";`. See [formal-induction.md](formal-induction.md#components) and
`examples/gate_component.dg` with `examples/gate_system.dg`.

### Contracts on return

A claim can also say what holds each time a process returns: at the end of its body and at every
`return`. An invariant cannot say that without a flag that the body sets by hand, and a `property`
says only that something happens in the end.

```danger
proc detach[i in 0..N]
    ensures own_sync on return { (visible >> i) & 1 == 1 } unless { failed }
{ .. }
```

- `ensures NAME on return { P }` is a claim named `NAME`. It is judged in the state just after the
  step that returns, and it is broken if `P` is false there. Each `unless { U }` is a condition under
  which the return owes nothing, such as a failure the operation reports: the claim is `P || U || ..`.
- `P` and `U` read what the process's own code reads at that point: its index, its locals, and the
  `shared` and `aux` state. So a contract can name the partition that this call detached.
- Once broken, it stays broken: the report's trace ends at the return that broke it.
- `expect [bug] => violates NAME;`, `accept NAME: ..;` and `danger coverage` name it as they name an
  invariant. `danger check` and `danger prove` judge it, and `danger audit` turns each comparison in
  it around, as it does those of an `assert!`, to see that a run tests it.
- A contract without `on return`, `ensures NAME { P }`, is an assertion at the end of the body: a
  failure of it is a `panic`, not a claim of its own.

See [examples/detach_sync.dg](../examples/detach_sync.dg) and [Contracts on return](claims.md#contracts-on-return).

## Specs and refinement

```danger
spec Consensus {
    var chosen: BTreeSet<u64> = BTreeSet::new();

    fair action decide(v in (0..PROPOSERS).map(own_value)) when chosen.is_empty() {
        chosen.insert(v);
    }

    invariant at_most_one: chosen.len() <= 1;
    property decides: eventually !chosen.is_empty();
}

refines Consensus { chosen: chosen.clone() }
```

**A spec is a TLA+ module written as guarded actions**
- `var`s define its state.
- Each `action NAME(PARAM in DOMAIN, ..) when GUARD { UPDATE }` is one disjunct of `Next`.
- Parameter domains are iterable expressions, evaluated in the state before the step. This is
  `\E v \in VALUES`.
- Fairness:
  - `fair action` is weak fairness on that action (`WF_vars(A)`);
  - `fair strong action` is strong fairness (`SF_vars(A)`);
  - an action without `fair` may never happen.
- `danger check --spec NAME` explores the spec alone, as TLC would, checking its invariants and
  properties under those assumptions. `danger test` does so for every spec that states any.
- A spec may have actions that can always fire. If it goes on past a million states and the file
  `refines` it, or a spec `refines` it, `--spec` searches it again up to the states that the
  program and those specs map to. They act as a
  `constraint`: a state outside of them is checked and not left, and the answer says so.
  `--max-states N` searches it without this bound.

**`refines`**
- A `refines` block maps the program's state onto each of the spec's variables.
- **What `danger check` requires:**
  - the mapped initial state is the spec's initial state;
  - every program step maps to a stutter or to a step of some enabled action.
- **Safety only:** refinement is checked for safety alone. When the spec has fair actions,
  `danger check` says so: the program's liveness has to be stated as its own `property`.
- **A spec that refines a spec:** `refines TARGET from SOURCE { VAR: EXPR, .. }` maps the
  variables of `spec SOURCE` onto those of `spec TARGET`, so a chain of specs (an engine onto a
  table) is checked one link at a time. `danger check --spec SOURCE` checks it with the same two
  rules, and `expect [..] spec SOURCE => violates TARGET;` names it. `danger prove` refuses it for
  now. The example is `crates/dangerc/tests/fixtures/spec_refines.dg`.

## Monitors

```danger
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

A monitor is a ghost state machine.
- **How events reach it:**
  - `announce EVENT;` runs the current state's matching handler within the announcing step.
  - Events of other types, and events no handler matches, are ignored. A monitor observes and
    never blocks.
- **Safety and liveness:** handlers may `assert`. A state marked `hot` is an obligation to leave,
  checked as `always eventually` (not in a hot state).
- **Reading the monitor:** it is ghost state named after the monitor, so ghost code and
  predicates can read it: `ExactlyOnceInOrder.next`.

Monitors are P's way to specify behavior in terms of events. `invariant` and `property` are TLA+'s
way, in terms of state. Both reach the same checker.

## Expectations and `danger test`

```danger
expect [] => pass;
expect [ignore_bit] => assertion;
expect [never_whiten] => violates detected;
#[slow]
expect [] model big => pass;
```

Ordinarily both explorers require the same verdict. When they model a
wait differently, put one local override on the same declaration.

```danger
#[expect_local(deadlock)]
expect [miss] => violates delivered;
```

In [this example](../crates/dangerc/tests/fixtures/wait_until.dg), `miss`
skips publication. The local checker disables the waiting process at
`load published until |v| v`. Once the publisher finishes, no process can
move and both local modes must report `deadlock`. MIR executes a loop that
yields and retries the load. A fair schedule can retry forever, so MIR
must report `violates delivered`. A different property name fails the test.

`#[expect_local(...)]` takes exactly one verdict and can accompany `#[slow]`.
For a named local violation, use `#[expect_local(violates(delivered))]`.
The parentheses around the name follow Rattle's attribute syntax.
The [expectation proofs](../proofs/src/Expectations.antt) show that a
missing verdict never matches, and that a single result can satisfy both
explorers only when their selected verdicts agree.

**Verdicts**
- `pass`
- `violates NAME, ..`: an invariant, transition, property, monitor or `refines` (named by its spec).
  A run must break each claim you name, and the first failure found must be one of them. The list
  means all of them, not any one: when the search breaks one named claim and ends without breaking
  another, the `expect` fails with `No run that this search made breaks ..`, or is undecided when a
  bound cut the search short. Name only the claims the variant must break.
- `assertion`: including panics and unhandled messages
- `deadlock`
- `proved CLAIM` or `proved CLAIM given CLAIM, ..`: [a proof](claims.md#expecting-a-proof) that rests on exactly those claims.
  With `for every size` after the claim, for every value of the params that the model allows

**`danger test FILE`**
- **Runs:** checks each expectation in both local modes or the selected MIR mode,
  then each spec that states properties.
- **Output:** prints one line per run, with the state count and time.
- **Exit code:** 0 if every verdict matches, otherwise [the worst mismatch](cli.md#claims).
- `--quick` skips expectations marked `#[slow]`.
- `scripts/verify.sh` runs it on every example.

## Decisions from the review

| Fable's finding | Decision |
|---|---|
| Observations anchored to wherever the checker forms a step | Anchoring is positional (principle 3). `transition` predicates are restricted to shared and ghost state, which both atomicity modes step identically. A `with { }` block naming the anchor is reserved, for when reduction can move steps. |
| A text pre-pass is an unproved second parser | In the Rattle fork, Danger's productions extend the proved grammar (principle 1). Danger keywords are reserved inside Danger bodies. |
| Fairness hard-wired | Added `strong` processes, and `fair` / `fair strong` actions in specs. Refinement says that it is checked for safety only. Per-action fairness inside programs is reserved. |
| No fault model | Added `mailbox(lossy, duplicating)` on the receiver. Crash and restart are reserved. |
| Unmatched messages silently deferred | Unhandled is a failure, and deferral is written as `defer`. `from` on an unordered mailbox is an error. |
| `forall` with an invisible extent and two meanings | `forall x in D { .. }`, and the per-index form of a property is `for`. |
| `model` constants in types | Kept for the prototype. Model builds are off the build path, so the cost is only a rebuild of the model. `param`, banned from types, is reserved for the Rattle fork. |
| Arm bodies cannot interleave | They can now: a receive whose arms interleave is lowered arm by arm. |
| `load .. until` under-specified natively | It is now specified: spin then yield, so no lost wake-up. `lock M until COND` adds condition variables. |
| `either` adds no power | Replaced by named `choose { .. }`, whose branch names are the hook for per-action fairness. |
| Cut `broadcast`, `ignore` | Cut: a `for` loop of sends and an or-pattern arm say the same thing. |

## Reserved for later

A name is never one of the words that Rust reserves for later (`abstract`, `become`, `box`, `do`,
`final`, `macro`, `override`, `priv`, `try`, `typeof`, `unsized`, `virtual`, `yield`): the checker
and the build are Rust, so Danger refuses such a name at its line.


These are in the design ([DESIGN.md](../DESIGN.md)) or the review, but not yet in the grammar:
- `prophecy` variables;
- `symmetric` process sets;
- weak-memory orderings such as `load(acquire) S`;
- per-action fairness inside programs (`fair strong link.deliver`);
- `with { }` anchoring blocks;
- `param` constants;
- crash and restart with `durable` locals;
- nondeterministic initial values;
- `dormant` processes and `spawn`;
- checking a spec's fairness through `refines`.
