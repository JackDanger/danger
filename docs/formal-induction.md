# Induction

`--prove` first tries induction over the shared words alone. What that
cannot prove goes to [induction through control flow](#induction-through-control-flow).

Run `danger check even.dg --prove`.
This example has two workers, each of which adds two to the same byte.

Danger proves with its own solver, `z3_dg`. It is written in Danger and is
part of the `danger` program, so there is nothing to install. It reads the
same SMT-LIB text as Microsoft's Z3 and has its option names, and shares no
code with it. Where a message says `z3`, or a saved proof says `z3 5.5.0`,
this built-in solver is meant.
[What a proof rests on](#what-a-proof-rests-on) says what you trust.

```rust
shared seq: u8 = 0;
proc worker[i in 0..2] { fetch seq += 2; }
invariant even: (seq & 1) == 0;
expect [] => pass;
```

The induction check establishes that the low bit stays clear after **any
finite sequence** of those additions, including when the byte wraps from
254 to 0. The explorer separately checks the two workers, and the report
puts [both answers](claims.md) under the claim's name. A proof that fails
leaves the claim to the search. Without a supported proof the search alone
decides, and the claim is then `checked` for the model's values only.

## What the checker accepts

Each state invariant compares one fixed-width integer word, optionally
masked with `&` and a literal, with a literal on either side of `==`, `!=`,
`<`, `<=`, `>` or `>=`. Each word has type `u8`, `u16`, `u32`, `u64`, `i8`,
`i16`, `i32` or `i64`. Initializers, masks and update operands must be
in-range integer literals, optionally suffixed with the matching type.

One invariant may be a NEGATED CONJUNCTION (`!(a == 0 && flag)`, up to a
few atoms): the define-fun reads every distinct word of the group (the
group's state width is the numeric words' common width; bool words render
as 0/1 at that width), the initial condition is the declared group, and
the transition is the model's joint statements touching any of the
group's words. The relation folds the model's branch conditions, so a law
whose truth rides arm-conditions reports the over-approximation (the
engine's recorded mixed-tier behavior) — state the write as a `cas` or a
packed word when the branch semantics matter.

One invariant may instead compare TWO such words of the same type with each
other (`a <= b`, `x == y`, either order — the compiler sorts the two names
and applies the operator AS WRITTEN over the canonical order, flipping it
exactly once on the swap, so `a <= b` and `b >= a` prove the same claim
and one obligation), where a `||`-disjunction binds
that same pair in every alternative. The define-fun then reads both words
(`x0`, `x1`); its initial condition is the declared pair; its transition is
the model's per-statement joint writes — each statement that writes one of
the two words applies its full write in one atomic step, an
`aux { a += 1; b += 1; }` block moves both counters together, and a
statement writing neither stutters them. A relation cannot cross two widths
or two signednesses. AnTT does not lower the relational shape yet; a
`--prove` request over relational invariants reports the solver's verdict for
each invariant and AnTT's recorded boundary, like every unsupported-for-AnTT
shape.

The word may be a shared atomic or a model-only ghost (`aux NAME: T =
INIT;` declaration with the same type rules). Ghost words participate like
shared words, and updates inside an `aux { .. }` block count as the ghost's
writes: the block must consist of whole statements `ghost OP= lit;` or
`ghost = lit;` with `OP` in `+`, `-`, `|`, `&`, `^`, naming a declared
scalar ghost. Statements that observe (`ghost = load x;`) or condition
cannot lower, and ghost code may not write a shared word. Ghosts stay
model-only: the pointer-free shape lets the checker read them like any
fixed-width word, but they never take a lock, never interleave inside one
statement, and never render into proof terms beyond these literals.

Processes can use scalar loads, stores, swaps, fetch operations, strong
or weak compare-and-swap, and fences, and may name ghosts in `aux`
blocks as above. The checker follows blocks and
`loop` bodies, including updates whose result goes into an inferred local.
Inside a lock region a store may compute its value from a local that holds
an earlier read of the same word. The local stands for that one read until
the next write, a shadowing binding, or a branch or loop that may change
it. A claim about two words also needs the read to be current. That holds
when every write of the word holds the same lock and none follows the read.
It checks each invariant independently. It declines unsupported syntax,
including data-dependent operands, arbitrary Rust, arrays, assumptions,
multiple-word predicates and quantified formulas. A model without a state
invariant has nothing to prove. Without `--prove` this analysis
asks the solver nothing.

A supported `guarantees tv_...` identity can accompany the invariant.
Translation validation must first prove that identity independently.
Induction never assumes a contract. A remaining unsupported or unproved
contract refuses the program, with exit code 3.

Declared `variant`s, `property` obligations, `fair` items and `recovery`
blocks do not block the request. Declared ghost words (`aux`) and their
well-formed `aux { .. }` statements do not block it either: they join the
transition relation like shared words. The transition relation forgets
the branches' conditions — except that a branch whose condition names a
declared `variant` (or its negation) contributes only the side the run's
`--variant` selection takes: the folded relation covers exactly the
selected run, the default selection folds every variant-false arm and
proves the base program, and a selected variant's amputation is proved
(the report records the selection). `--prove --variant NAME` checks that the
name is declared and records the selection in the report; the run derives
every obligation from the current model. The temporal
properties are separately machine-checked by the explorer, whose progress
argument the proof report records with its explicit fairness and recovery
assumptions; `--no-liveness` leaves each property `unchecked`, so the run
ends undecided.

## What a pass establishes

The compiler defines the complete predicate P once and passes it to
`danger_rt::engines::smt_induction::prove_inductive` in the fixed-width
bit-vector logic `QF_BV`. The runtime asks the built-in solver two separate
questions.

1. Does any initial value violate P? It checks `x = initial ∧ ¬P(x)`.
2. Can a step break P? It checks `P(x) ∧ T(x, y) ∧ ¬P(y)`.

The transition relation T permits the word to stay unchanged or to take
the result of any written update to that word. Stores and swaps replace
the word. A successful compare-and-swap requires the expected old value.
A failed attempt leaves the word unchanged, including a spurious failure.
Reads, fences and other words' writes also leave it unchanged. Each fetch
uses the declared width. Addition and subtraction wrap, and ordering
comparisons use the word's signedness. This includes every successful
checked arithmetic step in the model. An induction pass alone says
nothing about overflow errors, deadlock, liveness or other properties.

Forgetting control flow allows extra transitions. A failed step can
therefore start at an unreachable value or use an operation that is no
longer enabled. The diagnostic reports failure of induction. A reachable
counterexample needs a separate execution trace.

A bounded run can pass while induction fails. Starting a `u8` at 1, one
addition of 1 leaves it positive. Yet the transition from 255 to 0
violates `x >= 1`, so that predicate fails the second check.

Each question needs its own `unsat` answer, followed by a completion marker.
`unknown`, an error, and malformed or incomplete output leave the obligation
unproved. Each question has a fixed limit of work, which `DANGER_PROVE_WORK`
does not change. No other solver is started, and a `z3` on your `PATH` is not
used.

[FormalInduction.antt](../proofs/src/FormalInduction.antt), declaration
`from_runtime_queries`, proves the rule for arbitrary concrete states,
actions and projections onto a word. Assuming the initial condition admits
the start, every concrete step is covered by T, and neither query has a
witness, the predicate holds after every finite run. The theorem takes the
Rust translation and the built-in solver's `unsat` as given. Run
`proofs/check.sh` for the theorem and `cargo test -p dangerc formal::` for
the translation and the solver.

## Rust contracts in a Cargo workspace

Use these commands at the root of a workspace whose packages use local path dependencies.

```sh
danger check Cargo.toml --prove --json
danger audit Cargo.toml --json
danger build Cargo.toml --release --contracts
```

For example, put `pub mod math;` in `base/src/lib.rs` and this function in
`base/src/math.rs`.

```rust
#[requires(x < 255)]
#[ensures(|r| r == x + 1)]
pub fn inc(x: u8) -> u8 { x + 1 }
```

A second member with `base = { path = "../base" }` under `[dependencies]`
can call it from `app/src/lib.rs`.

```rust
#[requires(x < 255)]
#[ensures(|r| r == x + 1)]
pub fn inc(x: u8) -> u8 { base::math::inc(x) }
```

The two functions have separate proof identities. Change the caller's bound
to `x <= 255` to see the failing call. The JSON report gives each function's
source file. The audit first requires every function contract to have a proof.

The linker uses offline Cargo metadata (`resolve.nodes`) and visits all active
member library and binary roots under the selected features (`--features`, `-F`,
`--no-default-features`, `--all-features`, including optional workspace path
dependencies and `#[cfg(...)]` gating on items and trait/impl members). It
understands external modules (`mod m;`), `use` and `pub use` imports (plain,
aliased with `as`, grouped, nested, and `self`), local calls, `self`, `super`,
`crate`, workspace path dependencies including renamed dependencies
(`alias = { package = "base", path = "../base" }`), structs, inherent `impl`
blocks (including `&self`, `&mut self`, `old(self.field)`, and associated
functions), traits (explicit and default methods, generic callers, and
cross-crate implementations), and mixed Rust/model packages containing `.dg`
models alongside contracted `.rs` files. Each item receives a deterministic
canonical proof identity (e.g., `contract::base::math::inc`,
`contract::<app::Clock as base::Tick>::tick`, `contract::app::Counter::bump`)
that does not depend on feature flags, traversal order, or `.dg` models. Keep
contracts on plain functions and methods, including callers of functions with
preconditions. Only contracted bodies are verified. Private visibility, Rust
typing and borrow checking remain the compiler's job. The linker refuses glob
imports (`*`), conflicting duplicate imports, non-`#[cfg]` attributes, build
scripts, macro items, other target kinds and dependencies outside this subset.

The explicit `--contracts` release build takes the same checked snapshot,
removes contract attributes, and builds an isolated workspace with Cargo's
default release profile, original package names, editions, target paths under
`src/`, `[features]`, dependency feature/optional flags, and the selected
feature arguments. It omits custom profile settings. The output
is under `danger-contracts/<digest>/release` in Cargo's target directory.
Danger hashes the feature flags, staged manifests, relative paths and source
bytes to isolate the artifacts of distinct builds. It rechecks proofs on every
invocation and reuses the files of an identical snapshot after comparing their
contents.
For Boolean postconditions, [certified builds](cli.md#replay-a-rust-dependency-contract-without-an-smt-solver)
can replay all dependency certificates without SMT search. The only
cross-module elisions are complete fixed-array readers and guarded scalar
enum projections whose exact bodies pass the local checks. A caller's
precondition alone never authorizes unsafe indexing. Ordinary Cargo builds
retain their original behavior.

## Trait contracts

Run `danger check limit.rs --prove --json` on this file.

```rust
trait Limit {
    #[requires(x <= 100)]
    #[ensures(|r| r >= x)]
    fn apply(x: u8) -> u8;
}

struct Fast;
impl Limit for Fast {
    #[requires(y <= 200)]
    #[ensures(|v| v == y)]
    fn apply(y: u8) -> u8 { y }
}
```

The claim `contract::<Fast as Limit>::apply` checks the implementation
body against its own contract. It also checks that every input allowed by
the trait satisfies the implementation's requirements. For each such input,
every result allowed by the implementation contract must satisfy the trait
guarantee. Changing `y <= 200` to `y < 100` loses the input 100. Changing
`v == y` to `v <= y` loses the guarantee even if the code still returns `y`.
The rule is [`substitutable`](../proofs/src/BehavioralSubtyping.antt).
The SMT encoding of Rust expressions remains part of the trusted code.

Methods can read a local struct through `&self` or update it through `&mut self`.
Run `danger check tick.rs --prove --json` on this file.

```rust
trait Tick {
    #[requires(self.count < 100)]
    #[ensures(|r| self.count == old(self.count) + 1 && r == self.count)]
    fn tick(&mut self) -> u8;
}

struct Clock { count: u8 }
impl Tick for Clock {
    #[requires(self.count < 255)]
    #[ensures(|r| r == old(self.count) + 1 && self.count == r)]
    fn tick(&mut self) -> u8 {
        self.count += 1;
        self.count
    }
}
```

Danger checks each explicit implementation separately. A field in a trait
contract refers to that implementation's concrete field. In a postcondition,
`old(self.count)` denotes the entry value and `self.count` denotes the value
after the call. For a mutable receiver the result in the subtyping rule is a
pair of the returned value and the full receiver after the call. Delete
`&& self.count == r` from the implementation guarantee and the checker finds a
counterexample. The weaker guarantee would let an implementation return the
right number without changing the clock. If the trait promises to preserve
another field, the implementation contract must also imply that promise.

This check covers explicit and default trait methods, including across inline
or file modules. Arguments, return values and named struct fields must be `bool`
or fixed-width integers through 64 bits. Use a scalar expression or sibling
method call on `self` as the result. Mutable methods may update receiver fields
directly with `=`, `+=`, `-=` or `*=` and call sibling methods on `self`.
Contract predicates must be defined for every input in their domain. Once every
implementation of a trait is verified with consistent receiver field types,
bounded generic callers (`fn f<T: api::Tick>(c: &mut T)` or `where T: Trait`)
can use the trait's summary for both method and associated-function calls,
including `&mut T` receiver updates. Unverified traits are refused.

## Opaque handle parameters

Mark an integer or `Option` integer handle parameter with `#[opaque(h)]` (or
`#[opaque(h1, h2)]`; the older `#[fresh(..)]` spelling still works with a
deprecation warning). The attribute is stripped from emitted Rust and checked by
the contract prover: on every reachable path under `#[requires]`, an opaque handle
cannot be compared for equality with a literal or another handle (`==`, `!=`, or
a literal `match` arm), cannot be reassigned, and cannot overwrite a non-zero
integer slot or an occupied `Option` slot.

```rust
#[opaque(h)]
#[requires(slot < 4 && handles[slot] == 0)]
#[ensures(|r| r[slot] == h)]
fn bind(mut handles: [u64; 4], slot: usize, h: u64) -> [u64; 4] {
    handles[slot] = h;
    handles
}
```

## Claims about params alone

A claim that reads no shared word, no local and no `aux` state is as true in one state as in any
other, so it takes no induction. The prover asks the solver one question about it: is there a value of
the params that breaks it?

```rust
param A: u64 = 3;
param B: u64 = 5;
shared tick: u64 = 0;
proc idle { store tick = 1; }
fn lowest(a: u64) -> u64 { a & 0u64.wrapping_sub(a) }
invariant one_bit: (lowest(A) & lowest(A).wrapping_sub(1)) == 0;
invariant part: lowest(A ^ B) <= (A ^ B);
```

Such claims are decided side by side, one solver for each core up to 16, and beside no other claim.

- A `transition` compares two states, so it always takes an induction.
- A pass covers every value that the types and the constraints allow.
- A claim that fails names the values that break it, small ones if there are any. The explorer
  repeats the run at those values before the claim is called broken. A param above 64 is run only if
  it sizes nothing: no process, array, range or step reads it.
- A budget with a price is one claim, as `ios <= C * acked + D` over `aux` counters. A step adds to both
  sides, so the prover takes `C * acked` as one number, and `C * (acked + 1)` as that number and `C`. Where a
  few operations pay for the rest, state what is saved up as a lemma, as `ios + C * *buf <= (C + 1) * acked`
  for a buffer that is written out when it is full. This is the proof for every `C`.
- Where a claim multiplies two params, the prover first bounds the product by the ranges of its
  factors, tries the factors of a product that must be a known number, and splits a param by its high
  bits. Limits on the params, in the claim or in a `constraint`, make that work.
- An overflow or a panic while the claim is evaluated leaves `overflow` or `panic` open, as in a step.
- A claim that the solver cannot decide within its work limit is `not proved`, and the message says
  `z3 gave up on it` or `z3 spent its work limit on it`. No helper fact can help it. Split it into cases, constrain a param, or let
  `danger check` try the values you name.

## Induction through control flow

This engine follows each process's position, locals and branch conditions.
Peterson's lock, a ticket lock and two processes that each add one with a
claim of `<= 2` need it.

```rust
param N: usize = 8;
model { N = 2; }
shared next: u32 = 0;
shared serving: u32 = 0;
proc worker[i in 0..N] {
    let mine: u32 = fetch next += 1;
    load serving until |now| now == mine;
    label critical;
    fetch serving += 1;
}
invariant exclusion: forall a in 0..N { forall b in 0..N { a == b || !(worker[a].at(critical) && worker[b].at(critical)) } };
```

The prover knows some of what a process's position says without a fact: a local that every path to a
place last set to a literal, or to a local that held one, or whose `if` on a bool it has just passed,
holds that value there; and a process that a scenario `start`s stands at its start until its starter has
passed the `start`.

Read the scope in the message before relying on a proof.

- `every N` covers every value that the type and the constraints allow.
  `only with CAP = 2` covers the model's value alone. Params that size an
  array or divide are held at the model's value when no proof covers all.
  `danger prove` then reads the numbers in the facts it found as those params
  and keeps what holds for every size.
- `up to the first integer overflow` leaves overflow unproved at the lines
  it lists. `up to the first panic` does the same for panics.
  An overflow in evaluating any claim counts too, so a claim may be false in the very state in which
  another one overflows.
  A step that writes and then panics leaves its write for others to see. A claim
  that is false just then is proved only up to that panic.
- An access weaker than `seqcst` outside a mutex returns an arbitrary value.
  A proof that survives this holds under the weaker orderings.
- If a claim needs those values, the prover adds one of its own, `no_race`: no two processes
  are ever about to access one such word, or one element of such an array, unless both read it. Then every
  run is an interleaving, and each read returns the last write. That step is the DRF-SC theorem of RC11,
  which is cited and not proved here. A second pair of `proc`s that shares such words gets `no_race_2`, and so on. Each claim then holds in the runs that the proof of
  `no_race` covers too, and a saved proof lists `no_race` like the others. A program with a real race keeps
  the first reading, and there a claim that reads such a word directly is refused. An index that
  binds names of its own, a `recovery` and `#[model(havoc)]` also keep it.

A run that breaks a claim at other values of the params than the model's
breaks the claim, and the other claims are still tried. If the program is not
meant for those values, say so in the model: `constraint CAP >= 2;`.

The explorer first runs the program with those values. If it does not reach
the failure within 100000 states, or a value is too large to run, the claim
is unproved and the reason says that the run is not known to be one.

The engine first guesses plain helper facts, discards those that a small run
breaks and keeps the largest set that the solver proves inductive. If a claim is left
over, it searches from the failure: it takes the state before the step that
breaks the claim, tries the simplest fact that excludes that state and holds
in every small run, and proves that fact the same way. Facts range over
processes and array cells. The solver proves the final set again at full word width.
Where a process waits until a shared word is a number that it holds, the plain facts also say that no
two hold the same, and that a word is 0 or 1 unless that turn is still to come.
Where bits stall it, it reads the words as integers below their modulus, and a
model of the integers counts only once the words agree to it. Of `a % CAP`, with
`CAP` free, the integers know that two multiples of `CAP` are equal, `CAP`
apart, or at least twice that. This settles neighbouring slots of a ring.
Where a step takes more than a little work, it asks the integers about all hypotheses at once, and takes from
their answer the few that the proof needs.

Some bounds follow only from counting. If every number from `serving` to
`next` is held by some worker, then `next` is at most `serving + N`. The search
finds such facts, and a claim, `lemma` or fact may state one:

```rust
invariant held: forall j in serving..next { exists a in 0..N { !worker[a].at(idle) && worker[a].mine == j } };
```

The numbers may have any width, without a sign. One condition says which number a member holds, as
`worker[a].mine == j` does. The others may read what they like of that member. A condition that can
fail, such as a sum that may overflow, makes no count.

A claim or a fact may also count the processes at some positions, over the whole range of the
process set, and compare the number with anything. With `u64` counters in the lock above, this
holds for every `N`:

```rust
invariant served: (0..N).filter(|i| worker[*i].done()).count() as u64 == serving;
```

The filter may ask where a process is, what its locals hold, and what shared words and `aux` state
say of it, such as `voted[*i]`. With a filter that asks about another process, the claim is proved
only for a range with literal bounds. `count()` is a `usize` of 64 bits, so `as u64` keeps every value.

Claims that share no state are proved apart, several at a time, each with a budget of its own. Two
claims share state if both read a word, or if some step carries what one reads into what the other
does. `DANGER_PROVE_TRACE=1` lists the groups.

Where two filters count the same set, each step asks whether any process can pass both, or only one of
them. If none can pass both, the two counts fit in the set together: so no two majorities are apart.
State that a process votes once, for one side only, and that each tally is a count, and this holds for
every `N`. Here `voter[i]` sets `left[i]` or `right[i]` in the step that leaves `voted`:

```rust
lemma fresh: forall i in 0..N { voter[i].at(voted) || voter[i].done() || (!left[i] && !right[i]) };
lemma once: forall i in 0..N { !left[i] || !right[i] };
lemma lefts: yes == (0..N).filter(|i| left[*i]).count();
lemma rights: no == (0..N).filter(|i| right[*i]).count();
invariant one_winner: !(yes > N / 2 && no > N / 2);
```

When a claim is still left over, the report shows the step that breaks it and
the least that must be true before that step. The step may start from an unreachable state. Rule it out
with a [fact](#saved-facts). `transition` obligations are proved
over each step.

### Panic, overflow and deadlock

`--prove` tries these claims for every program that this engine can read, with or without a declared
invariant. One induction proves them together with the declared claims, so none rests on another.
What stays open is named in the `given` of the rest.

If all claims together need more work than there is, each gets a part of it. One that is proved then stands
beside the later ones with the facts that prove it, and those left over are tried once more beside
all that were proved.

- `panic` covers each `assert!`, explicit panic, `unwrap`, index, division and `choose` over an empty
  range, in processes, in claims and in the initial state.
- `overflow` covers the same places. When it is open, the engine lets the arithmetic wrap and proves
  what survives. The ticket lock above keeps `exclusion` and `deadlock` for `N <= 4294967295`,
  because more waiting processes than tickets would share one. When each process takes one `u64`
  ticket, no counter passes `N`, and every claim holds for every `N`.
- Both also cover what runs outside a step: the ends of a process range, each index of an array
  initializer, limits on params, the start of a weakly ordered word, and the values that a failed
  assertion or a `log!` prints. Only a build evaluates the arguments of `log!`, so the exploration
  never reports those. Code that the engine cannot read, in `aux` or in a `log!`, leaves both open at
  its line.
- An overflow that only billions of steps reach is found without running them. When one process can
  repeat a loop, or several can take turns, and each round adds the same amounts to words or to elements of
  arrays, the solver confirms that some round overflows.
  Bound the counter, or write `accept overflow: "REASON";`.
- `deadlock` holds when each state has a process that can step, or nobody waits. For any number of
  processes the engine names the one that a waiter needs: the holder of the lock, the last process
  to change the word, or the one that took the awaited value from a counter, whether a `fetch` or a
  `store` of the next ticket serves it. It also counts the processes past a `fetch`. Of processes that take locks inside
  locks it names the one that waits for the lock that is taken last, and the holder of that. So any
  number of them may take the locks of an array of any length, all from its first on or all from its last.
  A wait on a
  word that some access reaches with an ordering weaker than `seqcst` is never taken to end.
  When every lock has a level and every wait is for a lock or a semaphore's units, `deadlock` is
  settled by the lock ranks of S6 (`proofs/src/LockRanks.antt`), for any number of processes,
  elements and units, without the solver ([syntax-v3.md](syntax-v3.md#safety-rules)).
- `leak` concerns linear messages, so a program without mailboxes proves it at once.

State the missing fact as a `lemma` when one of these stays open. A deadlock report shows the state
in which nothing was shown to step.

Beside mailboxes and sets as `aux` state the engine reads each step at any message that it can take. A
process that waits at a `receive` can go on when a message to it waits that the `receive` does not
defer, or when it has an `else` arm. So `deadlock` needs to know who has a message: a lemma such as
`!sent(Msg::Ask to server) || waiting(Msg::Ask to server) > 0 || server[0].busy` tells it. Sets
computed from the rest of the state (such as `chosen = chosen_by(&votes);` in `examples/paxos.dg`)
are checked alongside the rest of the step, including any lazy iterator stages they build.

An array of locks has one claim to hold per lock. `lock g = bank[i]` reads `i` once, when it takes the
lock. The engine names the holder of each lock in an array of up to 8 locks whose length is a literal.
In a longer one it follows one lock, which stands for any of them. A claim reads the data as `bank[0]`, and a lemma asks
`locked(bank[0])`. `examples/bank.dg` proves transfers between any two accounts.
In a saved fact, `transfer[a].__at_source` is the index that `lock source = bank[..]` read in process
`a`. If the process has several locks named `source`, the second is `__at_source_2`.

It refuses these by line: `if let`, dormant processes, unwinding, contracts and a claim over more than
two processes of a set of unknown size. A refusal proves nothing. For an `exists` over a range
whose bounds are not literals, the proof tries the cells that the step and the
state before it name, what a comparison in the body asks for, as `N - 1` for
`exists j in 0..N { j + 1 == N }`, and both ends of the range unless the body reads a cell there. If none of these fits but some other member does, the answer is that the proof
does not find it, with the member if it is a small one.

A `let` or a pattern may give a second name to a `&mut` parameter or to a lock's data, as in
`let (from, to) = if down { (high, low) } else { (low, high) };`. Such a name cannot be returned,
stored or passed on inside a tuple.

A loop without an interleaving point is unrolled, for up to 512 turns. Its bound is a literal, or a
param that a constraint keeps below one, as in `constraint N <= 8;`.

A step may search a range whose bounds it loads, as in `if (0..v).any(|j| j == 7) { .. }`. The proof
takes both outcomes: that some member ends the search, and that none does of those it can name.
It names both ends of the range, and the numbers and names in the body. So does a claim that
compares or casts such a quantifier, or names it with `let`. Where a proof needs another member, join
the quantifier to the rest of the claim with `&&`, `||`, `!`, or in a branch of `if`.

The same holds of a question about an `aux` set or about messages, such as `seen.iter().any(..)` or
`seen.is_empty()`. In a step, `seen.len()` is some number that fits them: 0, 1 or more elements.

Several claims are proved together, and may rest on each other. If that takes too
much, each gets an equal part of the work. A claim that needs no helper fact is
proved again beside each later one, which may rest on it.

### Answers that come at last

`P leads_to Q`, `always eventually P` and `eventually P` are proved for runs of every length and, where
the program allows it, every value of the params, also `for i in 0..N` with any `N`. The one assumption is
[weak fairness](claims.md#a-process-that-waits-for-ever): a process that is not `unfair` moves if it stays
able to.

The prover looks for a measure of what is left to do. It is a list of words and of numbers for each place of
each process, read off every state of small instances. The solver then shows for the program itself that
while an answer is due no step makes the measure larger, and that some fair process can step, stays able to,
and makes it smaller. So a claim that rests on two processes in turn needs no hint.

A release is a step of its own here if the step that took the lock may reach it, and so is each release and
`send` of an `unfair` process. A `lemma` that a proof rests on must hold right before such a release too.

A promise whose answer the params that a scenario holds make true (`SCEN != 3 || ..` in a model of another
scenario), or whose ask they make false, holds in every state and is proved with no search, for those values.
While a declared claim is not proved, a promise is still searched for, with that claim assumed: its proof says
`given` it.

The proof may rest on the declared `invariant`s and `lemma`s. If a promise is left open, state what is true
while the answer is due, such as who holds the ticket that is served. For `for i in RANGE` with a param, write
the same range as the `proc` that the claim names. The prover declines `eventually always`, mailboxes, reads
weaker than `seqcst` that may race, a `recovery` and `#[may_panic]`. `danger check` still answers for the model's values.

### Bounds on steps

`property retired: released leads_to retired within K;` and `eventually P within K` become an invariant. The
proof adds a word that counts the steps since the oldest request without an answer, and shows that it stays at
`K` or below and that some process can step while it runs. No fairness is assumed. The steps are those of
`--fine`, so the least `K` that proves is the one that `danger check` counts.

The bound needs facts about where all processes are together. The prover reads them off small runs: the
combinations of places that none reaches, and at each other one the most steps that any took to come there, also by
the value of a word that takes few, and linear paces against loop counters and unsigned `param`s so bounds such as
`within 3 * N + 2` can be proved for every `N`. It declines a set of more than a few processes or of any size, a mailbox, a
read weaker than `seqcst` that may race, a `recovery`, and predicates that can panic. `danger prove` then lists the
property as open.

### Messages

The engine follows sends and receives in mailboxes of every kind, and in machines. For each kind of
message it keeps which were ever sent, which were ever received, and how many copies of each wait.
A `lossy` mailbox gets no copy of a send or one, and a `duplicating` one gets one or two.

The proof takes the same steps as the explorer: a `send` is a step of its own where anyone can
tell ([when claims are judged](syntax.md#when-claims-are-judged)).

The proof first forgets the order in which messages wait, so a receive may take any of them. This
covers every run of an ordered mailbox, and also runs that it does not have. If a claim is left, a
second attempt keeps the order of each two kinds of message that one process sends to an ordered
mailbox: a `receive` takes a message only when none of the other kind has to come first, unless it may
defer that one. The fact that carries such a proof is `!behind(Msg::A, Msg::B from p to q)`, which a lemma
can state too. There is no second attempt where the first ran out of work, since the order only adds to
it. A proof can show that no message waits behind another, and never that one does. Two
messages of one kind still overtake each other, and a claim that depends on their order stays
undecided.

The report of a stuck step lists the messages that matter in it, and which one the step takes. State
the missing fact as a `lemma` with a [claim about messages](syntax.md#claims-about-messages). A lemma
is proved like any claim, and helps to prove the others. One lemma for each kind of message is a
good start: what its sender knew, and what became true with it.

```rust
lemma own_votes: forall Msg::Vote { from, .. } from participant[p] in sent { from == p };
lemma committed_was_told: forall p in participant { p.state != Phase::Committed || sent(Msg::Commit to participant) };
```

In a long proof, say what each claim rests on:

```rust
lemma safe by one_value, promised, ready: forall Request::Accept { ballot: b, value: v } in sent { .. };
lemma fresh by (): forall a in 0..ACCEPTORS { !acceptor[a].at("start") || acceptor[a].promised == 0 };
```

The proof of a claim with `by` uses only itself, the claims named there and the helper facts, and `by ()`
names none. Its questions to the solver stay small however many lemmas the file has, and it gets work of its own, as
if proved by a run of its own. Two claims that need each other name each other, and are proved together or
not at all. A claim without `by` may use every other. To write such a proof, prove one lemma at a time with
[`--only` and `--assume`](#one-claim), then put the names given to `--assume` after `by`.
[paxos.dg](../examples/paxos.dg) is proved this way, for every number of ballots.

In a program with mailboxes the size of a process set is held at the model's value, unless a lemma
counts processes. State each tally as the count of the messages that it stands for, and a claim about
majorities holds for every number of voters:

```rust
lemma heard: one.votes == (0..N).filter(|i| received(Rep::Yes from voter[*i] to one)).count();
```

Other params stay free where the proof allows it.

The search has a limit of work. The solver counts its own steps, not seconds, so the same source gets
the same verdict on a slow or busy machine. A report of `undecided: time ran out on this machine` comes
from a guard against a hung solver and says nothing about the claim. The guard is 15 minutes, and
`DANGER_PROVE_GUARD=SECONDS` changes it.

`DANGER_PROVE_WORK=N` raises or lowers the work, in proportion to its default of 100,000,000. That number is
what one claim that reads only params may take. These limits follow it: the total of a run, the full-size
questions, a case of a spec, a function contract, and the search for a measure or a bound on steps.
These do not: the first quick round of guesses, trying and suggesting single facts, reading facts off
small runs, cutting the facts to a few, and the induction over the shared words alone. So more work helps
when a message says that the work limit was spent. When a fact is missing, state it as a `lemma`.

The built-in solver has two parts. A quick one (`solver/own.rs`) answers most questions of a search. Its
counterexample counts once it was tried on the question. When it finds none, that only decides what the
search looks at next. Every fact and claim that is reported as proved rests on an `unsat` from `z3_dg`.
`DANGER_PROVE_OWN=off` asks `z3_dg` everything.

`DANGER_PROVE_DUMP=DIR` writes each question that the solver does not decide to a file in `DIR`, whose
name starts with the claim and ends in `.smt2`. Comments at the top give the commands tried and their work
limits. `danger z3 -smt2 FILE` runs it again.

## Spacing between concurrent reservations

For a claim comparing two members of an indexed process set, the prover can
sample how far apart their local counters stay. For example, save this as
`reservations.dg` and run `danger prove reservations.dg`.

```rust
param N: usize = 3;
model { N = 2; }
shared next: u32 = 0;
shared active: u32 = 0;
proc worker[i in 0..N] {
    let start: u32 = fetch next += 2;
    label reserved;
    fetch active += 1;
    label busy;
    fetch active -= 1;
}
invariant disjoint: forall a in 0..N { forall b in 0..N {
    a == b || !worker[a].at(busy) || !worker[b].at(busy)
    || worker[a].start.wrapping_sub(worker[b].start) >= 2
} };
```

The first fetch reserves two adjacent indices. A worker can pause between
reservation and use, so a helper fact about busy workers alone may be too
weak. The search looks for positions where the local has taken different
values, then compares distinct workers at all those positions, including
one reserved and one busy. It proposes the smallest observed distance in
either direction around the unsigned word, and checks whether a shared
counter stays at least that far ahead of each reservation.

The search samples at most 1,500 states and four unsigned locals. It
uses the same induction checks as the other helper facts. A sampled
distance is never a proof. Here the saved proof of `disjoint` has three
facts and covers **every N up to the first integer overflow**. Overflow
itself may have a narrower scope. Replacing `2` with an unsigned `param K`
referenced by the claim lets the prover infer and verify the symbolic
distance `K` across distinct workers and against the shared frontier,
covering every `N` and every `K` up to overflow. Run
`danger prove reservations.dg --check`
to recheck the facts. Changing the first fetch to add one lets two busy
workers overlap, which `danger check` can show with three workers.

## Finding parameter-dependent costs

For a claim such as `reads <= C * acked`, the prover samples reachable states
from short runs and bounded breadth-first exploration across several valid
values of the parameters (including values shifted to satisfy `constraint`
relations). It tries the products of up to two varying parameters in such
claims (individually and jointly) with up to eight varying shared or auxiliary
words. Linear relations among those columns can express a cost per operation or
a credit for buffered work. For unbounded `aux` counters of type `Int`, unsigned
words and parameters are lifted with `as Int` so the mined equations cover every
value without wrapping or `"up to the first integer overflow"` caveats,
including constant-price equations with no `param`. The search emits no-wrap
lower bounds for fixed-width sides alongside inferred non-negativity and order
bounds (such as `acked >= 0`, `ios >= 0`, `(buf as Int) <= acked`, and
`buf <= C`). Each goes through the usual induction checks before it can support
a proof, so bounds such as `ios <= (C + 1) * acked` and
`ios <= (C as Int + 1) * acked` can be proved without a manual credit lemma. A
saved `C.wrapping_mul(acked)` is a fixed-width product; `Int` credit equations
remain unbounded across all parameter values.

## Specs

`danger prove FILE.dg --spec NAME` proves each invariant of `spec NAME` by
induction over its actions, with the state symbolic: every initial state
satisfies it, and from any state that satisfies the spec's invariants and
lemmas, every action whose guard holds, at every value of its parameters,
leads to a state that satisfies them again. The state is never explored,
so the proof covers every value of the params. A file with specs and no
process proves its only spec without `--spec`.

```rust
param N: u64 = 3;
spec Two {
    var x: u64 = 0;
    var y: u64 = 0;
    action up() when x < N { x += 1; y += 1; }
    action down(k: u64 in 0..N) when x >= k { x -= k; y -= k; }
    invariant le: y <= N;
    lemma same: x == y;        // a helper invariant, proved with the others
}
```

`le` alone is not inductive: from `x == 6, y == 7` (with `N == 7`) the
action `up` breaks it. The search finds the helper `Two.x == Two.y` by
itself, and a `lemma` in the spec, or `--try 'Two.x == Two.y'`, gives it.
A fact names a variable as `SPEC.var`. When a fact or a claim is not
inductive, the report names the action and the state before it, and the
state it leaves:

```text
not_inductive: it may be true, but it is not inductive across the step of `up` at line 5
    stuck at the step of up at line 5, whenever
        Two.x == 6 && N == 7
    which leaves
        Two.x == 7 && Two.y == 7
```

A claim that a run breaks gets the run, action by action. The helper facts go
to `FILE.SPEC.proof`. An action parameter takes the type written after its
name, or that of what bounds its domain, or of a variable, a param or a function's parameter that it
meets. Where nothing says the type, as for `k in 0..3` in `k - 1 < 0`, write `k: u64 in 0..3`; an empty range leaves
the action disabled, as the explorer has it. Variables of any type the prover
reads may be used, and arrays of a few thousand words and calls to the file's
pure functions, whose loops over literal ranges are unrolled, go into the
query. `property` claims of a spec stay with `danger check --spec NAME`.
`danger check --spec NAME --prove` proves the spec's invariants the same way
while the explorer checks the spec, and in `danger test` an
`expect [] => proved CLAIM;` of a spec's invariant proves that spec.

### By cases

An action whose step reads a few words that decide what it does, such as the
procedure and part that a slot of a world holds, can say so:

```rust
action step(s: u64 in 0..24) when runnable(world, s)
    split on world[sb(s)] in 1..3, world[sb(s) + 5] in 0..8, world[sb(s) + 3] in 0..4
{ world = turn(world, s); }
```

Then `danger prove --spec` proves the spec case by case: one query for each
literal value of each parameter and each value of each split word, with the
word written back as that literal, so that every read through it is a read at
a known place. A case whose guard and split values the claims rule out is not
built at all. Each case is built alone, so the memory of the proof is that of
its largest case. The prover also proves each split's cover: from any state
that satisfies the claims, the guard keeps every split word in its domain.
Where the cover fails, it names the state, and no claim is proved. `--cases`
proves a spec case by case without a split.

A domain that ends in `| _`, as in `split on st[0] in 0..16 | _`, is open: one
case for each value and one for the rest, where the word is none of them. An
open split needs no cover, since its cases are every state; the prover proves
that anyway. In the case for the rest, every branch that compares the word with
a value of the split, or with a bound past them, is decided, so that case is
small too.

Where the solver gives up on a case, and on nothing else, the prover splits that case
by itself. It takes the word of the spec's state that the step's branches
compare with the most literals (and the bounds they compare it with), splits
the case on those values with a case for the rest, and proves the new cases,
with a cover. Where it gives up on one of those, that one is split on the next
word, up to three words deep. It says which splits proved what, and the `split
on` hint that makes the same split every time. A split never proves more than
the cases do: a claim or a built-in claim is proved only when every case that is
left proves it and every cover holds, and a counterexample in any case fails it.
`--no-split` leaves the cases that the solver gives up on as they are.

A proof by cases keeps no facts: what it needs goes into the spec as a
`lemma`. When a claim is not inductive, it lists up to six counterexamples to
induction for each action: the case, the words of the state before that are
not 0 (as few as the solver allows), and what the step changes. Its arithmetic wraps,
so a proof holds whether or not a step overflows, and a counterexample says
when it rests on an overflow. A claim is proved only where reading the claim
itself does not overflow either. A claim that z3 gives up on counts as one that
breaks: the claims that assumed it are proved again without it. A counterexample also names each claim of the
file that the proof did not assume and that would rule out the step's
counterexamples: one that `--only` left out (assume it with `--assume`), or
one that is broken itself, which is settled first, since a claim that breaks
is not assumed by the round that proves the rest again. `DANGER_PROVE_JOBS` (2 by default) proves that
many cases at once, and `DANGER_PROVE_TRACE=1` prints a line for each. It also prints one for each question to the solver
and for each attempt at a proof: where its facts come from, how many claims it leaves open, and the work
and time it took. An attempt that spends its whole limit is where a slow proof loses its time. A line that
starts with `open:` names a claim that an attempt could not prove, and the step at which it failed.

A proof by cases also answers for the built-in claims. `panic` and `overflow`
are proved when neither the start nor a step or guard of any case can panic or
overflow, from a state where the claims hold. That is every reachable state, and only once every claim is
proved. Where the solver gives up on all the sites of a step at once, the sites are
asked about 32 at a time, and each group is halved where it still gives up.
What the proof holds of the params is said with each claim: a `bool` or an enum
is read at the model's value, `only with FAST = true`, and the model's constraints
limit the rest. `deadlock` holds by construction: each step is one action under one lock.
`--only` without `overflow` leaves overflows out. A spec whose invariants are
`true`, and whose actions may set any word, proves that a function is total:
`proof_total.dg` proves that none of its 16 procedures panics or overflows, for
every state and input.

### One claim

`danger prove FILE.dg --only CLAIM` reports on `CLAIM` only, which may be a built-in claim such as `panic`,
and gives it all the work of the run. The file's other claims are not proved: they are **assumed** at both
ends of every step, and the output says how many. Once earlier runs of this very text have
proved those, the claim is settled and the command exits with 0. Until then it says `CLAIM is proved only given`
the others and exits with 2, since a false one could have carried it. It saves no proof file.

`--assume LEMMA` (repeatable) takes a lemma that an earlier run proved as a hypothesis in every state and
does not prove it again. A run of the whole file records what it proves. A run with `--only` records its
claim once every claim that it assumed is recorded. A claim proved only up to an
overflow or a panic, or only for some sizes, gets no record. A lemma without one is refused with exit code 4.
The records are kept beside the builds for this text, these variants, model and spec, and this `danger`, so
an edit or an upgrade asks for the proof again.

`danger check FILE.dg --only CLAIM` searches the runs for a violation of that
claim alone, with panics and deadlocks, and leaves the other declared claims out.

`danger check FILE.dg --prove --spec NAME` gives the same proofs of the invariants, beside the search
of the spec at the model's values, which answers for the other claims.

Beside `refines NAME`, the search checks that each step of the program is a step of the spec, and
the proof covers the rest. The explorer runs the mapping and every action of the spec in each state,
so `panic` and `overflow` are proved only if none of those can fail there.

## Inferring loop invariants in function contracts

Save this function in `count.rs` and run `danger check count.rs --prove --json`.

```rust
#[ensures(|result| result == n)]
fn count(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while i != n { i += 1; j += 1; }
    j
}
```

Danger infers `i <= n` and `j == i`. It tries both directions for `!=` and discards
`i >= n` since it fails on entry when `n > 0`. Each time a candidate fails on
entry or after an iteration, the prover removes it and checks the remaining
ones together again (Houdini). The proof also checks overflow, the decrease of
`n - i` on each turn, and the return value on exit. It covers every `u64` input.
With cvc5 installed, `danger prove count.rs --solver cvc5` also asks cvc5 the
questions that the proof rests on.
On success, `danger prove` saves inferred facts for a contract-only file
in `count.rs.proof`. Keeping the extension leaves `count.proof` available for
a sibling model. `danger prove count.rs --check` reruns inference and proof,
then compares the saved text byte for byte. A missing or changed file leaves
the check undecided. The sidecar supplies no assumptions. Selecting individual
claims or variants skips this file.

Unsigned counters of the same width may also advance at different rates. Save
this function in `double.rs` and run `danger prove double.rs`.

```rust
#[requires(n <= u64::MAX / 2)]
#[ensures(|result| result == 2 * n)]
fn double(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while i < n { i += 1; j += 2; }
    j
}
```

Danger adds up literal increments and decrements for each counter. If the
second stride is a positive integer multiple of the first, that ratio suggests
an equality. Here the saved facts are `i <= n` and
`i <= 9223372036854775807 && j == i * 2`. The first half of the second fact
keeps multiplication safe even when evaluating the candidate on an arbitrary
loop head. Both halves must hold on entry and after each iteration. An
incorrect starting value or an overflowing update can defeat the proof.
Run `danger prove double.rs --check` to recheck the facts in `double.rs.proof`.

A constant difference in the starting values also works. In `double.rs`,
initialize `j` to `1`, change the postcondition to `result == 2 * n + 1` and
keep the same precondition. Run `danger prove double.rs` again.
The new fact is `i <= 9223372036854775807 && j == i * 2 + 1`. Starting at
`i = 3`, `j = 1` on `u8` instead suggests
`i >= 3 && i <= 130 && j == (i - 3) * 2 + 1`. Subtracting before multiplying
keeps the expression defined even at `i = 130`. The entire guard is proved
on entry and after each iteration.

A true relation can still be redundant. For example, add `let mut copy: u64 = 0;`
before the loop and `copy = i;` after both increments. The prover can discard
`copy == i` since nothing reads `copy`. After a successful proof it tries
dropping up to four counter relations, one at a time. Each deletion requires
a fresh proof of the entire function under the remaining facts. This bounded
pass keeps the guard used to prove progress and can leave redundant facts.

Inference applies to `while` guards comparing integer variables or literals
with `<`, `>` or `!=`, with a body of arithmetic assignments to typed integer
variables. It tries up to eight candidates per loop and eight removals per
function. Explicit `#[invariant]` clauses take precedence. A written
`#[decreases]` replaces the inferred distance. If induction falls short,
Danger tries ordinary unrolling, since an arbitrary loop head can be
unreachable. For a more complex loop, write the invariant explicitly.

## Components

A large model is slow to search and hard to prove, though most of its processes meet at a few shared
words. A `component` is a set of processes and the words they share, proved once in its own file with
`assume` and `guarantee` at its boundary. A larger model then uses it by those claims alone, in place of
its steps.

```rust
// gate.dg: proved on its own
component gate {
    owns state in 0..8;                      // only the gate's processes write it
    reads epoch in 0..EPOCHS;                // only the rest of the system writes it
    assume epoch_grows: epoch >= old(epoch); // what the gate needs of the rest
    guarantee bounded: state & 3 <= 2;       // what the rest may rely on
    guarantee stays_closed: old(state) < 4 || state >= 4;
}
shared state: u64 = 0;
shared epoch: u64 = 0;
proc taker[i in 0..2] { /* .. */ }
```

```rust
// system.dg: uses the gate by its guarantees
component gate from "gate.dg";
shared epoch: u64 = 0;                       // the word the gate reads, with its type and initial value
proc reader { let s: u64 = load state; /* .. */ }
```

**In its own file**, every `shared` word is one the component owns or reads, and no process writes a word
it reads. For each word it reads, the file gets an `unfair` process that may at any step change the word
to any value of its domain that every `assume` about the word allows: the most general environment.
Each `guarantee` is a `transition`, and each owned word gets `gate_domain_WORD`, a transition saying that
every change of it lands in its domain.

**In the file that uses it**, the owned words are declared as the component declares them. For each, the
file gets an `unfair` process, the summary, that may change it to any value of its domain that every
`guarantee` allows. No process of the file may write an owned word. Each `assume` is a transition,
`gate_assume_NAME`, and each word read gets `gate_domain_WORD`: the larger model has to keep what the
component assumed. A guarantee about one state, with no `old`, is also proved as `lemma gate_NAME`, so a
claim of the larger model can build on it.

`danger prove system.dg` first proves `gate.dg`, and refuses, exit 3, unless every claim there settles for
every value of the params. A `variant` that breaks an assumption breaks `gate_assume_NAME`.
A proof that holds only under a limit on a param, such as `N <= 3`, counts where the larger model states
that `constraint` in its own `model` block.

The rules are read in both files, so each constant, param, type and function that they name is declared
alike in both, and they name no process or `aux` word. A param may have another value. A `bool` on the boundary takes no
domain.

**Why it is sound.** Each proof rests on the other only for the steps before the one it judges. The
component's proof shows each of its steps keeps `G` whenever the rest kept `R` until then, since its
environment takes every `R` step. The larger model's proof shows each of its steps keeps `R` whenever the
component kept `G` until then, since the summary takes every `G` step. Induction on the length of a run
closes the circle: every step of every run of the real system keeps both (`every_run_keeps_both` in
[proofs/src/Components.antt](../proofs/src/Components.antt)). Each step of a Danger process writes at most one
shared word, so the summary, which changes one owned word a step, can take every step the component takes.
It reads the other words a guarantee names just before it writes. So a run of the real system is a run of
the larger model with the component's steps replaced, and an `invariant` or `transition` proved there
holds of the real system.

**What does not carry over.**

- **Liveness, except what a guarantee promises.** The summary is `unfair` and may stop, so a `leads_to`
  that needs the component to move passes only through a `leads_to` guarantee, and `deadlock` may be
  reported where the real component would go on without having promised to.
- **A component's locks, channels and cells.** Only `shared` scalar words cross the boundary.
- **Nesting.** A component file may not itself use another component.

### Liveness through a component

A guarantee may promise progress: `guarantee closes: epoch >= 1 leads_to state >= 4;`, with `P` and `Q` over
the words at the boundary only, no `old` and no `within`. In its own file it is a `property`, checked for every
run of the most general environment, which is `unfair` and may stop. Where the component is used it becomes
`__dgc_rely_gate_closes`, which the search takes of every run and never reports:

- a fair loop through states where `P` holds somewhere and `Q` nowhere is no run of the real system. The
  search takes those `P` states out of it and looks again, as it does for a starved strong action;
- a run that stops for good where `P` holds and `Q` does not is none either, and no `deadlock` is reported
  in such a state.

So `property closed: bumper.done() leads_to state >= 4;` in `examples/gate_system.dg` passes through the
summary alone, and fails with the guarantee deleted. `danger check` and `danger test` of the larger model
first run `danger check` of the component's file and refuse, exit 3, unless it passes there, at that file's
model values. `danger audit` takes the promises too. `danger prove` does not rest on them: a `leads_to` of the
larger model that needs the component to move is left to `danger check`.

**Why it is sound.** A run of the real system keeps the promise, since the component's file checked it for
every environment. With the component's steps replaced by the summary's it is a fair run of the larger
model, as the summary owes no step, and it still keeps the promise, since `P` and `Q` see only the boundary.
So a claim that holds of the fair runs that keep every promise holds of the real system
(`judged_on_kept_runs` in [proofs/src/Components.antt](../proofs/src/Components.antt), which proves both
steps: `fairness_crosses_the_boundary`, given that the rest's processes step alike in the two loops, and
`the_promise_crosses_the_boundary`, given that the replacement leaves the boundary as it was). A loop inside a set
of states with no `Q` state keeps the promise only if it passes no `P` state (`a_kept_loop_passes_no_trigger`),
so taking the `P` states out loses no run that keeps it. A run whose stem passes `P` and whose loop passes
neither is judged still: that may cost a false alarm, never a wrong pass.

## Saved facts

`danger prove lock.dg` cuts the helper facts to a few that still prove every
claim and saves them in `lock.proof`. Commit the file. `danger check --prove`
then proves those facts again in one pass and searches only if they fall
short.

```text
solver "z3 5.5.0";

proof exclusion {
    fact next >= serving;
    fact forall a in 0..N { !worker[a].at(critical) || worker[a].mine == serving };
}
```

What holds for each process of a set, or for each two of them, is saved once, as
`forall a in 0..N { .. }`, wherever that form proves the claims too.

The file is only a hint. Each fact is proved from the program like a claim,
or dropped. A wrong, stale or hostile file can cost time or leave a claim
unproved. It never proves a false one. `check` never writes the file.

A fact is one predicate in the syntax of a `lemma`, without `let`, `if` or
calls that choose. A claim in the file can name a position the same way. A fact can also say:

| Form | Meaning |
|---|---|
| `w[a].at("store x = 1")` | `w[a]` is about to run that statement. Add `, 2` for the second of several alike. `fetch x += 1` also names `let t = fetch x += 1` |
| `locked(pool)` | Some process holds the lock |
| `w[a].added(x)` | How much `w[a]` has added to `x`, where the engine counts it |
| `total(x)` | The sum of `added(x)` over all processes |

Facts about messages use the [syntax of claims about them](syntax.md#claims-about-messages), as in
`forall Msg::Vote { ballot, .. } in sent { ballot > 0 }`. The steps
show whatever a tried fact asks about, also where no claim of the file does. Where the proof needs something that no fact can say, such as
who sent a message that waits in an `unordered` mailbox, `danger prove` saves
nothing and names the claim and what it needs to know.

A `lemma` or a saved fact can also name what the arm of a `receive` bound: `server[0].ballot`, where
`server` stands in `Ask::Prepare { ballot } from client => { .. }`, is that ballot, and
`server[0].client` is the index of the sender. Say at which place, since elsewhere it is the message of
the last such arm, or 0. Only the prover keeps that message, so an `invariant` cannot name its parts.

`proof panic { .. }`, or `overflow` or `deadlock`, holds what a built-in claim needs beyond the plain
guesses that the prover makes by itself. Where a panic, an overflow or a stuck state is left open,
the prover works back from it, as for a declared claim, to facts that rule it out. These facts are proved
together with the plain guesses, and `--check` fails if they no longer hold or no longer suffice.
Where the plain guesses took long to find, the few that count are saved here too.

`open;` in the block of such a claim, or of a `property`, says that a long search found no proof of it. A
check does not search again once all that it cannot prove from the file is marked so. `danger prove lock.dg` does.
`open unless CAP;` says the same of a proof for every `CAP`: the only one found holds `CAP` at the model's value.

`proof [torn] exclusion { .. }` is a proof of the variant `torn`. `hold CAP;`
says that the proof keeps `CAP` at the model's value. `given overflow;` says
that the proof stops at the first overflow, and `--check` tries no more of that claim or lemma.
`given constraint;` says that no claim was proved without the model's constraints on its params, so `--check` tries none without them.
Run `danger prove lock.dg --fresh` to write the file again after an upgrade of `danger`: a newer prover often
finds facts that are quicker to check. `trail { .. }` at the end says, in letters that only `danger` reads, which
hypotheses each question needed, but for the smallest. A check starts from those and asks the solver all the same, so a wrong
trail costs time and proves nothing. After an edit it still serves the questions that the edit does not reach.
It also names the measure that proves a `leads_to` or an `eventually`, which a check then proves without looking for one.
`solver "z3 5.5.0";` stands for the solver built into `danger`, under the version of Z3 whose language it
follows. Microsoft's Z3 had no part in the proof. `--check` warns when the file names another solver.

### Search every state instead

Some params say only how often a loop turns, as `ROUNDS` in `round += 1; if round > ROUNDS { break; }`.
Where nothing but such conditions reads the counter, `danger prove` and `danger check --prove` also search a
copy of the program that leaves the counter out and may stop the loop at any turn. Every run with any `ROUNDS`
is a run of the copy. If the search ends, each invariant, transition, `panic`, `deadlock` and `leak` that holds
in all its states is `checked, every value of ROUNDS`. The other params keep the model's values. A property
that needs the loop to end and an `overflow` do not carry over, and keep the answer for the model.

This settles a small number of processes with large steps, where induction needs many facts. `danger prove`
turns to it when induction leaves a claim open, and saves `solver "every state";` with `hold` for the params
that kept their values. `--check` then searches again and compares.

After an edit run `danger prove lock.dg` again. It starts from every fact that
still holds and prints which ones it added and removed.

Two questions have separate answers.

| Question | Command | Exits 0 when |
|---|---|---|
| Is every claim settled? | `danger prove lock.dg` or `danger check lock.dg --prove` | Each claim is proved, so is everything its proof rests on, and no run was found that breaks `panic`, `overflow` or `deadlock` |
| Is the saved proof current? | `danger prove lock.dg --check` | The saved facts alone prove every claim, given no more and no less than the file says, and none is stale |
| Does another solver agree? | `danger prove lock.dg --check --solver cvc5` | It answers `unsat` to every question that the proof rests on |

Once the declared claims are proved, `danger prove` also reports `panic`,
`overflow`, `deadlock` and `leak`. If a real run breaks one, that is the answer: it exits 1,
unless the program says `accept deadlock: "REASON";`. One that merely stays open does not change the
exit code unless a declared claim rests on it. Take two `u8` counters `a` and `b` that a loop raises in
turn, and the claim `b <= a`. It holds only up to the first overflow. `danger prove` saves
that proof, names the claim and `overflow` in an `open:` line and exits 2, since
[a proof reaches no further than what it rests on](claims.md). `--check` exits
0 and prints the same `open:` line. Run `danger prove . --check` in CI to keep every file
current and `danger check --prove` to decide the claims. In `--json`, `saved`
answers the second question and `open` lists what the first still lacks. A `property`, a
`refines` and any other claim that no proof here speaks of is named as `not_checked`, and `next` is the
command that decides it.

### Ask a second solver

`danger prove FILE.dg --check --solver PROGRAM` first checks the saved proof with the built-in solver. Then it
puts each question that got `unsat` there to `PROGRAM`, in a new process and without the built-in solver's
settings. `PROGRAM` is cvc5 or Microsoft's Z3, which you install yourself. The Z3 may not be version 5.5.0,
since Danger takes that number for its own solver. Without the program the command ends with exit code 4.

The proof counts only if every answer is `unsat` again. A question that `PROGRAM` answers `sat`, or not at all
within its limits, ends the command with exit code 2. It is kept in a `.smt2` file, which the message names.
For a question with remainders or divisions of words, cvc5 may instead refute a weaker question about
integers, which implies the first. The output says so.

With this a fault in the built-in solver alone cannot let a false proof pass. It says nothing of how Danger
turns a program into questions, which [real runs](#holding-the-engines-to-real-runs) test. Nor does it cover the
[induction over the shared words alone](#what-a-pass-establishes), which `danger check --prove` runs first.

### Suggest a fact

When a proof is stuck, run the command after `next:`. It tries the suggested
fact together with those you tried before. If you know a stronger fact, try
that instead.

```sh
danger prove lock.dg --try 'forall a in 0..N { !worker[a].at(critical) || worker[a].mine == serving }'
```

| Answer | Meaning |
|---|---|
| `completes` | It holds, every claim has a proof, and the proof is saved |
| `insufficient` | It holds. The next stuck step follows. Pass this fact again beside the next one |
| `holds` | It holds and the proof does not need it |
| `false` | A real run contradicts it. The explorer ran it |
| `not_confirmed` | The prover names a run that contradicts it, and the explorer did not reach it |
| `not_inductive` | It may be true. The step that escapes it follows |
| `depends` | It holds only while the unproved claims do |
| `refused` | It says nothing about this program |

`danger prove` follows its own suggestions for a few steps before it prints
one. A suggestion is the widest simple fact that rules a stuck step out and
that no state of the runs tried contradicts. It says of itself whether it is
proved. It compares words only with each other and with the program's own
constants, so it never excludes just the one value of a counterexample. Each
command adds one fact, and after six there are no more suggestions.

If its suggestions do not end in a proof, it reads facts off the states of
small runs, tries them all at once and keeps those that the proof needs:

| What the runs show | A fact it writes |
|---|---|
| Words that always add up | `sent.wrapping_sub(taken) == s.held` |
| Words close to each other | `sent.wrapping_sub(taken) <= 4` |
| One remainder | `n % 2 == 0` |
| As many processes at a place as a word says | `((0..N).filter(\|i\| p[*i].at(cs)).count() as u64) == inside` |
| How many messages of a process wait | `!q[a].at("start") \|\| waiting(M::A from q[a] to sink) == 0` |
| What a long array of a process holds, whole or up to an index | `forall c in 0..p[b].s.len() { p[b].s[c] == 1 \|\| p[b].i <= c }` |

Each holds everywhere, wherever a flag has one value, or wherever a process is
at one place. When `next:` ends in `--try 'FACT'`, none of this was enough and
the reason has to come from you.

A fact that a reader should see belongs in the source as a `lemma`. A `lemma`
is explored by the checker too, so it cannot use the forms in the table above.

## What a proof may license

With `--prove --release` a proved bound can become a range that LLVM
assumes. Each proof carries a certificate naming its engine, variants,
param values, assumptions, memory order and arithmetic. A bound is used
only if arithmetic wraps everywhere in the proof, the order is sequentially
consistent, no assumption remains, no panic is left open, and each param is
unconstrained or equal to the built value.

If every operation of the program is sequentially consistent, such a proof also removes checks and
synchronization (`crates/dangerc/src/{facts,alone}.rs`):

- **An index of a shared array is not checked** once it is proved that no process panics.
- **A word is a plain variable** if no run comes to a state where two processes are both about to access
  it and one of them writes. Then every run orders those accesses by other operations.
- **A `Mutex` is not locked** if no process comes to it while another is there or in its region.

Danger states the last two claims itself, for each word and lock where the text does not already show
them. There is nothing to write in the source, and a claim that is not proved changes nothing. `load until`,
a lock with `until`, and an array of locks always keep their synchronization. So does a debug build, and a
verdict build, which proves the generated code on its own.
[Three programs](../bench/native/README.md#what-a-proof-removes) show the difference.

## Holding the engines to real runs

`formal::soundness` proves random programs and runs every interleaving of
each accepted one, also when the proof starts from false facts or has to count
processes. Another test holds the integers against the words on random formulas.
`tests/soundness.rs` compares those runs with the
checker. After changing an engine, search further.

```sh
DANGER_SOUNDNESS_SEED=1 DANGER_SOUNDNESS_PROGRAMS=100000 DANGER_SOUNDNESS_CONTROL=1000 DANGER_SOUNDNESS_FACTS=1000 \
  DANGER_SOUNDNESS_COUNTS=1000 DANGER_SOUNDNESS_WORDS=20000 \
  cargo test --release -p dangerc -- soundness the_integers --nocapture
```

### What a proof rests on

You trust the solver built into `danger` unless you [ask a second one](#ask-a-second-solver). A proof holds if
each of these does. Only the second is checked while it proves. The others are tested.

| Part | What holds it to the truth |
|---|---|
| The program is turned into the right questions | Random programs, each accepted claim held against every interleaving (`formal::soundness`) |
| A contradiction between clauses or in linear arithmetic | The solver replays each derivation that its search finds, in separate code. One that does not replay counts as no answer. An `unsat` that simplifying alone finds has no derivation, and rests on the next two rows. An answer [kept from an earlier run](cli.md) is not replayed again |
| The question is turned into those clauses: simplifying, substituting, expanding arrays, turning words into bits | `words_are_what_trying_them_all_says` asks random questions in every way that a proof does and compares with trying every value, also for the hypotheses that an answer names |
| The same for integers | `integers_are_what_trying_them_all_says` |
| The proofs of the examples | Every night cvc5, which shares no code with the built-in solver, answers every question again |

The tests that try every value use words of two to four bits, and the same code serves every width. After changing the
solver, search further, and put a fault in the rule you changed to see that the test finds it:

```sh
DANGER_SOUNDNESS_SEED=1 DANGER_SOUNDNESS_BITS=60000 cargo test --release -p dangerc --test z3_dg -- trying_them_all
```

Every night `.github/workflows/soundness.yml` does all of this with programs that no earlier run has tried.
To repeat a failure, start the workflow by hand with the first seed from its summary.

## Checking the same model with AnTT

With a prebuilt AnTT checker, `danger check even.dg --prove --json` runs
both backends. Set `ANTT` to the executable and `ANTT_HOME` to the
`rattle/antt` directory containing `lib/native`. Without overrides, Danger
looks under its own `rattle/antt` for a release or debug build. An ordinary
`check` does not start AnTT. With no configured checker a proof request
reports that it skipped AnTT, and warns if that left project proofs
unchecked. The solver's induction checks and the explorer are still required. An
explicit checker that cannot run fails the request.

The compiler shares the validated word widths, two’s-complement literals,
masks and update operations with the SMT backend. Ghost words (`aux`)
share it too: a ghost lemma is generated exactly as a shared word's would
be. It generates a separate
AnTT library for the model. Each initial lemma reduces the actual predicate
at the declared initial value to `true`. For `u8` and `i8`, each distinct
writer also gets a lemma stating that every byte satisfying the predicate
still satisfies it after that update. AnTT checks all 256 inputs with
`native.Bool.of_all_below`. Arithmetic wraps modulo 256. Signed comparisons
order the bit patterns after rotating by half the modulus. A failed
compare-and-swap preserves the old byte. For wider words AnTT checks only
the initial predicate and reports that limit when the word has writers.
The built-in solver checks induction at every supported width. Neither backend takes an
unsupported expression as an assumption. The separate translation
validator handles supported `tv_` contracts.

[FormalInduction.antt](../proofs/src/FormalInduction.antt) proves in
`from_byte_lemmas` that the initial and per-update facts imply preservation
along any finite sequence of byte updates. The theorem assumes updates
produce bytes. Applying it to a program relies on the compiler accurately
covering its writers, and on AnTT’s kernel and native natural-number
operations. Run `proofs/check.sh` to check the theorem. With `ANTT` and
`ANTT_HOME` set, `cargo test -p dangerc --test antt_integration` exercises
both successful and failing generated proofs.

### Lemma chains

A model can name helper predicates as induction steps:

```danger
lemma y_even: (y & 1) == 0;
invariant y_bounded: y <= 254;
```

Under `--prove`, the driver proves each lemma in declaration order (each
with the lemmas before it assumed at both ends of the step) and proves
every invariant last with the whole lemma chain assumed. The chain's
fixture is the bounded counter above: `y_bounded` is not inductive alone
(the forgotten branch's odd wrap 253 -> 255 breaks the bound) and the
counterexample names exactly that step; with the lemma, the bound proves.
A lemma's finding reports its own analysis (`lemma`), so the per-invariant
pass counts stay one per invariant.

Run `danger check examples/lemma_decomposition.dg --prove` to see it. With an
AnTT checker configured, the AnTT kernel cannot elaborate the byte lemma for an
unsigned order comparison whose update wraps, as in `y <= 254` with
`fetch y += 2`. The failed AnTT proof is reported and is not waived because the
solver proved the claim.

The AnTT-side record of the same decomposition is
[FormalInduction.antt](../proofs/src/FormalInduction.antt), section
`-- the lemma chain's two-element shape`: `helper_preserved` mirrors the
solver's first obligation and `from_lemma_chain` composes a run of the
target under the helper's covers premise. An n-element chain applies the
shape forward in declaration order.

## Hand-written project proofs

Danger also checks `proofs/src` beside the model or at the root of its
Cargo package or repository. It copies the actual `.antt` files recursively, preserving
`Lib.antt`, nested modules and any project-owned `Obligations.antt`.
Without a root module, Danger lists the top-level modules in a generated
root. This convention uses the standard and native libraries and the
`nat` extension from `proofs/check.sh`. A project can supply a name in
`proofs/antt-project.json`. Other manifest options and symlinked source
entries are unsupported. Project declarations and model lemmas have
separate results. A hand-written proof establishes only its own statement.

Each invocation asks for fresh kernel reports using
`antt report --declared --no-cache`. Success requires accepted reports
covering every staged file and generated lemma, with no holes, additional
assumptions or rejected declarations. Generated errors identify the
model’s source line. Hand-written proof errors identify the source module.
Projects shared by several selected models are checked once per invocation.
Danger checks the selected paths and file contents again before publishing
the verdict. It ignores old `DANGER_ANTT_CACHE` marker files.

## Runtime SMT API

Your own Rust program can use the same induction. `danger` gives this API its
built-in solver. A program that links `danger_rt` by itself does not get it: there
the API starts a `z3` program from `PATH`, or the one given to `set_z3_path`, so
install Z3 for that.

`danger_rt::engines::smt_induction::prove_inductive` checks caller-written
SMT-LIB terms in two separate solver contexts. The caller supplies a
faithful state encoding, a transition relation covering every step and
the same predicate over the current and next variables. The API cannot
infer that correspondence from the two strings.

`prove_inductive_batch` checks several such obligations in one session:
each keeps both queries inside its own `push`/`pop` segment, so its
assertions and its verdict cannot leak into another obligation's context,
and one obligation's answer is never reused for another. The session only
shares the solver's process startup, logic selection and parsing. An
obligation the batch cannot answer falls back to a `prove_inductive` run
of its own, which reports the counterexample it finds. The compiler uses
the batch when several invariants share one word's obligations and one
solver session each.

The lower-level `run_z3` accepts a single query with a logic selection,
declarations, assertions, `(check-sat)` and an optional final `(get-model)`.
The supported syntax excludes quoted symbols, strings and comments.
A `sat` answer needs a complete model. Z3's `-model` option requests it
only when satisfiable. For `unsat`, the solver must exit successfully after
a single answer and a completion marker. The result is `Unavailable` for
unsupported syntax, missing evidence, solver diagnostics or `unknown`.
