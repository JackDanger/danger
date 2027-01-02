# What each construct means

This page says what the items and statements of a `.dg` file mean, how messages are received, and when a
claim is judged. `danger help language` shows the language on one page, and
[syntax-v3.md](syntax-v3.md#the-grammar) has the grammar. Everything that is not shown here is Rust:
expressions, types, traits, generics, closures and macros.

- **Interleaving is visible.** Another process can run only at a `load` (also `load .. until`), a `store`, a
  `swap`, a `fetch`, a `cas`, a `lock`, an `acquire`, a `receive`, a `send`, a `start` or a `label`. The code
  between two of them is one step.
- **Predicates are ordinary expressions** over the program's state. Temporal words such as `leads_to`
  stand only at the top of a `property`.
- **One file is the whole experiment:** the model's sizes, the variants that add bugs, and the verdict
  expected of each. `danger test` checks them all again.

## Items

| Item | Meaning |
|---|---|
| `shared NAME: T = INIT;` | State shared between processes: an integer or a `bool`, which is atomic, an array of them, a `Mutex<T>` or a `Semaphore` |
| `aux NAME: T = INIT;` | State that exists only in the model. Real code cannot read it |
| `param NAME: T = V;` | A constant: `V` in the native build, and what a `model` block says in the model |
| `variant NAME;` | A `bool` that is `false` unless `--variant NAME` or an `expect` line selects it |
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
| `fair strong PROC;`, `fair weak PROC;` | The [fairness](#properties) that liveness claims may assume of a process set or one member |
| `model [NAME] { PARAM = EXPR; constraint EXPR; .. }` | Values for checking. The unnamed block is the default, `--model NAME` picks another. A `constraint` limits what the search follows and the values a proof covers |
| `accept CLAIM: "REASON";` | Lives with not knowing whether [a claim](claims.md#accepting-a-gap) holds. The reason is a plain string without escapes. An unknown claim, a second acceptance and an acceptance of a settled claim are errors. |
| `expect [VARIANTS] [model NAME] [spec NAME] => VERDICT;` | A verdict that [`danger test`](#expectations-and-danger-test) checks. Takes `#[slow]` and `#[expect_local(VERDICT)]` |

`#[model]` and `#[native]` keep an item, `proc` or `machine` in one build, for helpers that differ in whole.

An atomic `static` of the file counts as `shared` state if each use is a `load`, `store`, `swap`, `fetch_and`,
`fetch_or`, `fetch_xor` or `compare_exchange` with a written ordering, so `M.store(1, SeqCst)` is
`store M = 1`. A claim reads it as `M.load(SeqCst)`. `fetch_add` wraps where `fetch M += 1` stops, so declare a counter `shared`.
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
- `dormant`: does not run until a `start`.
- `mailbox<M>`: the process receives messages of type `M`. `mailbox<M, reply R>` lets it answer: `from caller`
  then binds a `Pid<R>`, and each sender must have a `mailbox<R>` itself.
- `mailbox<M>(unordered, lossy, duplicating)`: any combination of these disciplines:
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

| Statement | Meaning |
|---|---|
| `let x = load S;`, `load S[i]` | Reads an atomic |
| `let x = load S until \|v\| COND;` | Waits until `COND` holds of the loaded value `v`, which becomes `x`. In the model the process is disabled until then, so a wait adds no states. Natively it spins, then yields |
| `store S = e;`, `swap S = e` | Writes. `swap` gives the old value |
| `fetch S += e` (`-=`, `&=`, `\|=`, `^=`) | One atomic update. Gives the old value |
| `cas S: old => new` | A `Result`: `Ok` if `S` held `old`, else `Err` with the value it held |
| `lock g = M [until COND] { .. }` | `g` is `&mut` to the data of the `Mutex` `M` inside of the block. With `until`, waits until the lock is free and `COND`, which reads `*g`, holds. Leaving the block in any way, also by `break`, `return` or `?`, releases the lock |
| `receive { ARMS }` | Takes a message ([below](#selective-receive)) |
| `send to TARGET: EXPR;` | `TARGET` is `node[k]`, `coordinator` (a process without an index), or a `Pid` |
| `choose(LO..HI)` | Every value is explored. A native run picks one at random |
| `choose { NAME => { .. } NAME => { .. } }` | Every branch is explored. A branch that then blocks stays blocked |
| `aux { .. }`, `aux let x = e;` | Only in the model. May read real state, never write it |
| `aux { announce(EXPR); }` | Feeds every `monitor` that observes the type of `EXPR` |
| `assert!(e);` | Fails the `panic` claim where `e` is false. Inside `aux`, only the model runs it |
| `label NAME;` | Names a point for `proc[i].at(NAME)`. A claim can also name a point by the statement that comes next, as in `proc[i].at("store x = 1")`, or `.at("store x = 1", 2)` for the second of several alike |
| `start worker[k];` | Starts a `dormant` process |
| `if`, `while`, `loop`, `for`, `match`, `break`, `continue`, `return` | As in Rust |

- Without an `@`, an atomic operation is `seqcst`. `load@acquire`, `store@release` and the others set an
  [ordering](tutorial.md#5-memory-orderings-mpmc_queuedg).
- `me` is the running process's `Pid`. Its index in its set is the name between the brackets.
- A local that lives across a step is part of the model's state. It needs a written type where its first
  value does not show one: an integer literal, `None`, a `match`.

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

A request and its reply:

```danger
#[derive(Clone, Copy)]
enum Ask { Double(u64) }
#[derive(Clone, Copy)]
enum Answer { Is(u64) }

proc client[c in 0..2] mailbox<Answer> {
    send to server: Ask::Double(c as u64);
    receive { Answer::Is(n) => { assert!(n == 2 * c as u64); } }
}
proc server daemon mailbox<Ask, reply Answer> {
    loop { receive { Ask::Double(n) from caller => { send to caller: Answer::Is(2 * n); } } }
}
property answered for c in 0..2: eventually client[c].done();
expect [] => pass;
```

**Message types**
- Derive `Clone, Copy` for a message that may stay unread. Any other message is *linear*: it must be
  received before the program stops, or `leak` breaks, and an arm must name each of its fields, so `_` and
  `..` are refused.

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
  20 ms, or after the time in `else after(DURATION)`, with nothing to take.

**Arm bodies**
- Arm bodies may contain interleaving statements and may leave the loop around them.
- A pattern's bindings are immutable, and stay bound across the arm's steps.
- `from` is rejected on an `unordered` mailbox, which does not keep senders.

### P-style machines

```danger
machine receiver daemon mailbox<Msg>(lossy, duplicating) {
    var delivered: u64 = 0;

    start state ExpectZero {
        entry { log!("waiting for bit 0"); }
        on Msg::Data { bit: 0, value } => {
            aux { announce(Delivery::Delivered(value)); }
            send to sender: Msg::Ack { bit: 0 };
            goto ExpectOne;
        }
        on Msg::Data { bit: _, .. } => { send to sender: Msg::Ack { bit: 1 }; }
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
- `invariant` and `property` see every `shared` and `aux` global by name.
- They also see each process set as a slice of its processes' locals: `node[0].active`,
  `worker[1].at(cs)`, `consumer[0].done()`, and `node[1].started()`, which holds once the process has
  taken its first step. `at(cs)` is checked at compile time, so a misspelled
  label is an error. `worker[1].after(cs)` holds at `cs` and wherever every path from the process's
  start passes `cs`: past the label whichever way the process went, so a claim can say how far it has
  got (`!shutdown.after(stopped) || stopping`). Where two branches join, a process that may have taken
  the other one is not after a label in this one, and in a loop the head is after a label only if the
  label comes before the loop. An `if` that the params a proof holds decide (the scenario's param,
  [host.md](host.md#scenarios)) has only the branch that runs, in `danger check` as in `danger prove`. A `proc` without an index is one process, so `consumer.pos` and
  `consumer.done()` mean `consumer[0].pos` and `consumer[0].done()`. A set that has an index needs it
  even with one member.
- They can ask [which messages were sent](#claims-about-messages), received or still wait.
- A `transition` sees only `shared` and `aux` state, because a process's locals change at a
  granularity that depends on the atomicity mode, and the two modes must agree.

```danger
invariant quiet: forall n in node { !n.active } && in_flight == 0;
invariant someone_black: exists k in 0..N { node[k].black };
transition positions_only_advance: old(enqueue_pos) <= enqueue_pos;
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
- **Exceptions:** `unfair` processes get no fairness. `fair strong worker;` gives a process set strong fairness:
  if it can move again and again, it moves. Write it for a process that waits for a lock which others keep
  taking, if the real lock hands out turns.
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
- A built program (`danger build`) checks a contract whose `P` and `U` read only what the process
  holds, its index, its locals and the params, at each return: a build with debug assertions panics
  there, naming it, and a release build says so on stderr, counts it and goes on. One that reads
  `shared` or `aux` state is judged by the checker and the prover alone, since another thread may
  change that state between the return and a check.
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

A monitor is a state machine that exists only in the model.
- **How events reach it:**
  - `aux { announce(EVENT); }` runs the current state's matching handler within the announcing step.
  - Events of other types, and events no handler matches, are ignored. A monitor observes and
    never blocks.
- **Safety and liveness:** handlers may `assert!`. A state marked `hot` is an obligation to leave,
  checked as `always eventually` (not in a hot state).
- **Reading the monitor:** it is `aux` state named after the monitor, so `aux` code and
  predicates can read it: `ExactlyOnceInOrder.next`.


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
- `overflow`, `deadlock`, `leak`: these are no claims' names, so not `violates deadlock`
- `unproved CLAIM`: `danger prove` must not prove it, as with a variant that has a bug
- `proved CLAIM` or `proved CLAIM given CLAIM, ..`: [a proof](claims.md#expecting-a-proof) that rests on exactly those claims.
  With `for every size` after the claim, for every value of the params that the model allows

**`danger test FILE`**
- **Runs:** checks each expectation in both local modes or the selected MIR mode,
  then each spec that states properties.
- **Output:** prints one line per run, with the state count and time.
- **Exit code:** 0 if every verdict matches, otherwise [the worst mismatch](cli.md#claims).
- `--quick` skips expectations marked `#[slow]`.
- `scripts/verify.sh` runs it on every example.

## Reserved words

A name is never one of the words that Rust reserves for later (`abstract`, `become`, `box`, `do`,
`final`, `macro`, `override`, `priv`, `try`, `typeof`, `unsized`, `virtual`, `yield`): the checker
and the build are Rust, so Danger refuses such a name at its line.

Every name that starts with `__` is reserved, and so are `me` and `pc` for a local.
