# Danger grammar v3

This is the grammar `danger` implements ([v2](syntax.md) is superseded); the Rattle fork's
proved parser has the items listed under
[changes made for the proved parser](#changes-made-for-the-proved-parser).
[The prototype](#the-prototype) lists what `dangerc` implements of this page, what it checks
differently, and its limits. Every listing below is an example in `examples/`
that `scripts/verify.sh` checks.

The goal it is written against: a language strictly better than Rust and than Rattle, built in a
tight edit-run loop, and compiled to the fastest code available on any architecture, with one
meaning on every backend. [The ledger](#strictly-better-the-ledger) says where v3 reaches that
and where it does not.

## Principles

1. **One meaning, in two parts.** A program's meaning is a deterministic core and a
   nondeterministic envelope.
   - **The core** is everything a single thread computes: arithmetic, casts, layout, aborts and
     their kinds, the order of a thread's own operations. Every backend must agree on it bit for
     bit.
   - **The envelope** is what the semantics leaves open: scheduling, which message a weakly ordered
     read returns, `choose`, addresses, NaN payloads, and when a resource abort (stack, heap,
     tables) strikes. A backend may narrow the envelope and may never widen it.
   - A program that a backend cannot run with that meaning is rejected for that backend. It is
     never run differently.
2. **Grammar carries meaning. Attributes carry advice or layout.** Inlining, specialization,
   prefetch, profiles and wake-up strategy are attributes that any backend may ignore. Nothing a
   backend may ignore is in the grammar, and nothing in the grammar may be ignored.
3. **A proof may remove a check or license an optimization. A missing proof never changes
   meaning, only speed.** Overflow, bounds and cast checks are in the program until a checked
   proof removes them. No build mode removes them.
4. **Three tiers of assurance, always labeled.** A fact about a Danger program is *proved* (Rattle
   and AnTT, for all sizes), *checked* (explored by `danger check` within stated bounds), or
   *assumed* (fairness, environment, trusted translation). Every verdict prints the tier of each
   claim. The tiers have different words in the source: `ghost` is proof text, `aux` is model
   state.
5. **Each Danger construct starts with a contextual word, decided with at most two more tokens.**
   The proved keyword table is untouched. [The table](#contextual-words) lists each word and its
   lookahead.
6. **Interleaving is written, and it is an expression.** A thread lets another run only at `load`,
   `store`, `swap`, `fetch`, `cas`, `cas_weak`, `fence`, `lock`, `receive`, `label`, and a call to
   a function that contains one. These work on any place of the right type, including a field
   behind `&self`, so a lock-free structure is a `struct` and not a set of globals.
7. **Anchoring is by operation.** `aux` code belongs to the most recent interleaving operation its
   thread executed. That is defined by execution order and not by where the checker cuts steps, so
   no reduction, atomicity mode or memory model can move it.
8. **Nothing on the build path is whole-program.** A dev build parses outlines, compiles changed
   bodies and patches the binary. Predicates, `aux` code, specs, monitors, models and expectations
   are skipped by brace matching. Mover classes, footprints, robustness and proofs are computed by
   `danger check` and by proved builds, never by `danger build`.
9. **One file is still the whole experiment.** Parameters, bug variants and expected verdicts live
   in the source, and `danger test` re-checks every claim.

## The dialect

A `.dg` file is Rattle in the Danger dialect, `#![dialect(Danger)]`. It differs from plain Rattle
in three settings, each chosen so that an unproved program still has one meaning:

| Setting | Plain Rattle | Rust dialect | Danger dialect |
|---|---|---|---|
| `a + b`, `a[i]`, `a / b`, `a << n` | Proof obligation, unchecked | Check that aborts | Check that aborts, removed only by a checked proof |
| `n as u8` between integers | Proof obligation | Truncates | Check that aborts if the value changes; `wrapping_as` truncates |
| Float arithmetic | Proof that no NaN arises | May be NaN | May be NaN; payload and sign are in the envelope |
| Dropping a value | Linear unless `Drop` | Always droppable | Linear unless `Drop`, as plain Rattle |

`.rs` and `.rt` modules may sit beside `.dg` modules and call each other, as Rattle's dialects do
today.

## The grammar

Notation: `"word"` is a literal, `[x]` optional, `{x}` repeated, `expr`, `type`, `pattern`, `block`
and `antt` are Rattle's own rules. `cond` is Rattle's `condition`, an expression in which a bare
struct literal is not allowed.

### Items

```
item        := shared | aux_item | param | variant | proc | machine | invariant | transition
             | property | fair | spec | effect | refines | monitor | model | expect | accept | record | codes | names | fresh | shape | cover | coverage | rattle_item

shared      := "shared" IDENT ":" type ["level" expr {rule}] "=" expr ";"
rule        := "ascending" | "gated" "by" IDENT | "held" "across" IDENT {"," IDENT} STRING   (S6)
aux_item    := "aux" IDENT ":" type "=" expr ";"
effect      := "effect" IDENT "(" [IDENT ":" type ("," IDENT ":" type)*] ")" ["->" type]
               "by" IDENT "." IDENT ["returns" IDENT] {"waits" | "blocking" ["for" expr]} ";"
param       := "param" IDENT ":" type "=" expr ";"
restarts    := "restarts" expr ["keeps" IDENT {"," IDENT}] ";"   (one per program; see docs/cli.md)
variant     := "variant" IDENT ";"
record      := ["pub"] "record" IDENT "packs" ("u8" | "u16" | "u32" | "u64") "{" [rfield {"," rfield} [","]] "}"
rfield      := (IDENT | "_") ":" ("u1" .. "u64" ["of" IDENT] | "bool") ["at" INT]
fresh       := "fresh" IDENT ":" type "in" (IDENT {"," IDENT} | "|" IDENT "|" expr) ["except" expr] ";"   (also in a spec; used as `fresh!(IDENT, expr)`)
codes       := ["pub"] "codes" IDENT ":" ("u8" | "u16" | "u32" | "u64") "{" IDENT "=" INT {"," IDENT "=" INT} [","] "}"
names       := ["pub"] "names" IDENT ":" ("u8" | "u16" | "u32" | "u64" | "usize") ["as" IDENT] "{" entry {"," entry} [","] "}"
entry       := IDENT | STRING "as" IDENT
shape       := ["pub"] "shape" IDENT ":" type "=" expr "prod" expr ";"
cover       := "cover" IDENT ["[" IDENT "in" INT (".." | "..=") INT "]"] ":" expr ";"     (also in a spec)
coverage    := "coverage" IDENT "for" IDENT "in" rows "{" {cline} "}"
rows        := INT (".." | "..=") INT | "[" INT {"," INT} "]"
cline       := "column" STRING ":" IDENT "[" IDENT "]" ["when" IDENT cmp INT {"&&" IDENT cmp INT}] ";"
             | "names" STRING {"," STRING} ";"
             | "optional" [STRING] IDENT "in" rows ["because" STRING] ";"

proc        := "proc" IDENT [index] {modifier} {clause} block
index       := "[" IDENT "in" expr "]"
modifier    := "daemon" | "unfair" | "dormant" | "idle" | mailbox
mailbox     := "mailbox" "<" type ["," "reply" type] ">" ["(" discipline {"," discipline} ")"]
discipline  := "unordered" | "lossy" | "duplicating"

machine     := "machine" IDENT [index] {modifier} "{" {mvar | mlaw | state} "}"
mvar        := "var" IDENT ":" type "=" expr ";"
mlaw        := "ghost" IDENT ":" antt ";"
state       := ["start"] ["hot"] "state" IDENT "{" {entry | handler | defer | timeout} "}"
entry       := "entry" block
handler     := "on" pattern ["from" IDENT] ["if" expr] {clause} "=>" block
defer       := "defer" pattern ";"
timeout     := "else" ["after" expr] "=>" block

invariant   := "invariant" IDENT [covers] ":" expr ";"
covers      := "covers" STRING {"," STRING}     (after the name of any claim; docs/cli.md#requirements)
transition  := "transition" IDENT ":" expr ";"
component   := "component" IDENT "{" {boundary} "}"     (docs/formal-induction.md#components)
             | "component" IDENT "from" STRING ";"
boundary    := ("owns" | "reads") word {"," word} ";"
             | ("assume" | "guarantee") IDENT ":" expr ";"
word        := IDENT ["in" expr ".." expr]
property    := "property" IDENT ["for" IDENT "in" expr] ":" temporal ["decreases" expr {"," expr}] ";"
             | "property" IDENT ":" expr "overtaken" "by" expr "at" "most" expr "until" expr ";"
temporal    := promise ["within" expr ["ticks"]]
             | "eventually" "always" expr
promise     := expr "leads_to" expr
             | "eventually" expr
             | "always" "eventually" expr
cell        := "cell" IDENT ["guarded" "by" IDENT] "{" {cvar | ctrans | cwait} "}"    (docs/host-emit.md)
cvar        := "var" IDENT ":" ("bool" | "u8" | "u16" | "u32" | "u64") "=" (literal | IDENT) ";"
ctrans      := "transition" IDENT "(" [binding {"," binding}] ")" ["when" expr] ["notifies" ("all" | "one")] block
cwait       := "wait" IDENT "(" [binding {"," binding}] ")" "until" expr ["unless" IDENT {"," IDENT}] ["for" expr] ";"
stop        := "stop" IDENT ";"                    (`S.stop();` ends every wait `unless S`; `S.stopped()`)
anchor      := "anchor" IDENT ";"                  (`captures A, B` after a task's or job's pool; `release A;`)
fair        := "fair" ("weak" | "strong") action_path ";"
action_path := IDENT ["[" expr "]"] ["." IDENT]

spec        := "spec" IDENT "{" {mvar | storage | action | invariant | lemma | property} "}"
storage     := ("durable" | "volatile") IDENT ":" type "=" literal ";"
             | "crash" "epochs" INT ";"
             | "recovery" (block | "{" "step" block {"step" block} "}")
action      := ["fair" ["strong"]] "action" IDENT "(" [binding {"," binding}] ")" ["when" expr] [split] block
split       := "split" "on" expr "in" domain {"," expr "in" domain}   (a hint for danger prove)
domain      := INT ".." INT | INT "..=" INT | "[" INT {"," INT} "]"
binding     := IDENT [":" type] "in" expr | IDENT ":" type      (no domain: only an effect or a history gives it)
refines     := "refines" IDENT ["from" IDENT] "{" IDENT ":" expr {"," IDENT ":" expr} [","] "}"
monitor     := "monitor" IDENT "observes" type "{" {mvar | state} "}"

model       := "model" [IDENT] "{" {IDENT "=" expr ";" | "constraint" expr ";"} "}"
expect      := "expect" "[" [IDENT {"," IDENT}] "]" ["model" IDENT] ["spec" IDENT] "=>" verdict ";"
accept      := "accept" IDENT ":" STRING ";"
verdict     := "proved" claim ["given" IDENT {"," IDENT}] | "unproved" claim | "pass" | "violates" claim {"," claim}
             | "assertion" | "deadlock" | "race" | "leak"
claim       := IDENT | IDENT "." IDENT                                (a claim, or SPEC.CLAIM)

clause      := Rattle's clauses: "requires" antt | "ensures" [IDENT] antt | "total_if" antt | ..
             | "ensures" IDENT "on" "return" "{" expr "}" {"unless" "{" expr "}"}   (a proc's, docs/syntax.md#contracts-on-return)
```

| Item | Meaning |
|---|---|
| `shared NAME: T = INIT;` | State shared between threads. `T` is `Sync`. A scalar `T` that the target can make atomic stands for `Atomic<T>`, and an array of them for an array of atomics. `level N` gives a `Mutex` or `RwLock` its level. An array whose length is a `param` is initialized by a closure from index to element, `= \|k\| k as u64`. `#[align(N)]` on the item sets its alignment. |
| `shared lanes: Semaphore level 3 = 16;` | A count of free units under a lock, `16` at the start: the capacity, a literal or a `param`. Only `acquire` takes and gives units; a claim reads the free ones as `*lanes`. A semaphore's level orders its wait as a lock's does (S6). |
| `level N ascending`, `level N held across E, .. "WHY"` | On an array of locks, its elements may nest in ascending index order. `gated by CV` on a mutex or an array of them: each release notifies the condition variable `CV` after it, and its C++ type is a `GatedMutex` ([cli.md](cli.md)). On a lock or semaphore, it may be held across the `blocking` effects named, for the reason given (S6). `held across sleep` lets time pass under it: `sleep for D` and `wait .. for D` (S6). `#[host("NAME")]` gives a lock the C++ name `danger locks --header` writes, `#[host(class = "C", name = "M")]` makes it the member `M` of the class `C`. |
| `effect .. by S.a blocking;` | The host's call may take unbounded time: a Keeper or S3 request, a wait for a pool. No leveled lock is held across it unless the lock says `held across` it (S6). |
| `effect .. by S.a blocking for D;` | In a model with a `clock`, each call takes up to `D` ticks, chosen by the explorer, before its action: a convoy behind a lock held across it is measured with `within K ticks` ([host.md](host.md#time-under-a-lock)). |
| `effect .. by S.a blocking [for D] faults[(lost, unknown)];` | Each call may lose its session before the action runs (`lost`) or run the action and lose its reply (`unknown`): the call is the `bool` that says whether the reply came, and the explorer tries every outcome ([host.md](host.md#requests-that-fail)). |
| `aux NAME: T = INIT;` | State that only the model runs. Erased from every native build. |
| `param NAME: T = V;` | A constant in native builds. In a model build it is a value fixed before the first step, which a `model` block may override. It may not appear in a type or a const generic, except as the length of a `shared`, `aux` or local array declared with it. |
| `variant NAME;` | A `bool` that is `false` unless selected (`danger run --variant NAME`, or an `expect` list). A constant in native builds, a start-up value in model builds. |
| `record NAME packs u64 { a: u8, b: u24, f: bool at 40 }` | The layout of a packed word, declared once. See [Records](#records). |
| `fresh Key: u64 in objs, snap except 0;` | A pool of handles: `fresh!(Key, v)` is `v`, and breaks `panic` if a place of the pool holds `v`. See [Fresh handles](#fresh-handles). |
| `codes Rs: u64 { OK = 0, NONODE = 1, ERR = 6 }` | Named integer codes, each its own value. See [Codes](#codes). |
| `names containers: u64 as CONT { parts, blocks }` | An ordered table of names: `CONT_PARTS = 0`, .., `CONT_COUNT`. See [Names](#names). |
| `shape NAME: T = MODEL prod PROD;` | `const NAME: T = MODEL;`, and the size production runs at, for `danger lint`. See [cli.md](cli.md#shape-lint). |
| `cover NAME: EXPR;`, `cover NAME[p in A..B]: EXPR;` | A state that some run should reach. `danger check` prints `COVERED` or `UNCOVERED` for each goal, and never fails on one. See [cli.md](cli.md#coverage-matrix). |
| `coverage NAME for p in A..B { .. }` | Which goals each kind of model must reach, for `danger coverage`. |
| `proc`, `machine` | A set of threads. A machine is a proc that loops over one `receive` per state. |
| `invariant`, `transition`, `property` | As v2. `leads_to` replaces `~>`, and `eventually always` is added. |
| `fair weak A;`, `fair strong A;` | Fairness on a named action. |
| `durable`, `volatile`, `crash epochs`, `fsync failures`, `recovery` in a spec | Declare words, a crash bound, and an optional flush-failure bound. End an action or recovery step with `fsync();`, `fsync(w1, w2);`, or `fsync(...) else { .. }` to flush all or selected durable words and model failed flushes. A crash may interrupt recovery between `step` blocks. See [storage specifications](formal-analysis.md#storage-specifications). |
| `spec`, `refines`, `monitor`, `model`, `expect` | As v2. `model` may hold `constraint EXPR;`, which reads what an invariant reads and never a mailbox or a lock's owner, so both atomicity modes prune alike (`proofs/src/Stuttering.antt`, `constraints_agree`). Verdicts gain `race` and `leak`. |

An `idle` proc moves only in a state where no fair, non-idle proc can, and `within K ticks` bounds a
`leads_to` by the steps of the idle `clock` rather than by all steps. Both serve the host forms,
`clock`, `condvar`, `task`, `pool`, `job`, `events` and `callback`, which [host.md](host.md)
describes with their statements.

`#[model]` and `#[native]` keep an item in one build. `#[inductive]` on an `invariant` asks for the
proof obligations of [proved invariants](#beyond-the-bounds). `#[total]` applies to a `proc`,
`machine` or handler.

### Records

A record names the fields of a word that the program packs by hand, so that every copy of the layout
comes from one line:

```rust
record Inc packs u64 { n: u24, r: u32 }              // n in bits 0..24, r in bits 24..56
record Slot packs u64 { op: u8, role: u8, _: u16, page: u16, det: bool at 48 }
```

Fields go up from bit 0, each after the one before it; `at BIT` places one, and `_: uN` leaves bits
unused. A field is `uN` (1 to the width of the word) or `bool`. Danger refuses, at the field's line,
a field that runs past the word, overlaps another, or repeats a name. Each record is ordinary Rust
in the program, named after the record in snake case:

| Item | Meaning |
|---|---|
| `inc_pack(n, r) -> u64` | The word with these fields, every other bit 0 |
| `inc_n(w) -> u64`, `slot_det(w) -> bool` | A field of a word |
| `inc_set_n(w, v) -> u64` | The word with one field replaced and every other bit kept |
| `inc_fits(w) -> bool` | Whether no bit outside the fields is set |
| `INC_N_SHIFT`, `INC_N_BITS`, `INC_N_MAX`, `INC_N_MASK`, `INC_MASK` | The layout as constants |

A value too wide for its field never wraps into its neighbour: `inc_pack` and `inc_set_n` panic
with ``"`Inc.n` does not fit in its 24 bits"``, so `danger check` breaks `panic` with that
message and a run, `danger prove` does not prove `panic`, and a native build stops. A record adds
nothing to a state: the state holds the same word as before, and a model that replaces its shifts
and masks by a record has the same states (`crates/dangerc/tests/records.rs`).

`danger emit FILE.dg --records rust` and `--records cpp` write the layout for the code that runs
outside Danger, such as an executor, from the same declaration. See [cli.md](cli.md#locate-generated-files).

### Fresh handles

An object key, a statement id, a tombstone or a mutation id must not name a thing that is still live,
or that a snapshot still holds. A pool says where its handles live, and each place that makes one
says so:

```
spec Store {
    var objs: [u64; 2] = [0; 2];
    var snap: [u64; 2] = [0; 2];
    var next: u64 = 1;
    fresh Obj: u64 in objs, snap except 0;
    action put(i in 0..2usize) when objs[i] == 0 { objs[i] = fresh!(Obj, next); next += 1; }
}
```

`fresh!(Obj, EXPR)` is the value of `EXPR`, after an `assert!` that no place of the pool holds it, so
a handle that aliases a live or held one breaks `panic` with ``"`Obj` handle is still live or held"``
in the checker, the prover and a native build. A place is a variable that holds one handle, or an
array of them; `in |k| EXPR` gives any condition on the state that says `k` is in use. `except 0`
names the value that means "no handle". A pool reads the places the model already has, so it adds
nothing to a state. `crates/dangerc/tests/fixtures/fresh/reuse.dg` has five real reuse bugs, each a
variant that breaks `panic`.

### Codes

A status, an operation or a kind is a small integer in a word. `codes` declares such a family once:

```
codes Rs: u64 { OK = 0, NONODE = 1, BADVERSION = 2, ERR = 6 }
record Reply packs u64 { status: u3 of Rs, ver: u16 }
```

Each code is a constant, `RS_OK` .. `RS_ERR`, of the declared type, and `rs_known(c)` says whether `c`
is one of them. Two codes with the same value, two with the same name, or a value too wide for the
type are refused, so two loose constants can no longer share a value by accident. A field
`status: u3 of Rs` must hold every code in its bits, and `reply_pack` and `reply_set_status` break
`panic` with ``"`Reply.status` is no `Rs` code"`` for any other value, in the checker, the prover and a
native build alike. `danger emit --records` writes the codes too, with `rs_name(c)`, the name of each
code, for the code outside Danger (`crates/dangerc/tests/records.rs`). `danger emit --abi cpp|rust`
writes them with the rest of what code outside Danger must agree on: each codes family as an
`enum class` too, every integer constant and param with its value, each constant that a `shape`
changes in a `model` and a `prod` namespace (`--prod FILE` gives other production values, as for
`danger lint`), the names of the processes and functions, the tables of [names](#names), and the
records (`crates/dangerc/tests/abi.rs`).

### Names

A table of names in order, such as the containers of a codec, is indexed by constant in the program
and read by string outside it. `names` declares the order once:

```text
names table_containers: u64 as CONT { parts, blocks, "replica ids" as REPLICA_IDS }
```

It stands for `const CONT_PARTS: u64 = 0;`, `CONT_BLOCKS = 1`, `CONT_REPLICA_IDS = 2` and
`CONT_COUNT = 3`, and `danger emit --abi cpp` writes the strings beside them in the same order,
`std::array<std::string_view, 3> table_containers = {"parts", "blocks", "replica ids"}` (in Rust,
`TABLE_CONTAINERS: [&str; 3]`). An entry is a name, which is also its string, or a string with
the name of its constant. Without `as PREFIX` the prefix is the table's name in upper case. A
repeated name or string, and an entry named `count`, are refused.

**Modifiers**
- `daemon`: may block forever, and does not count as unfinished.
- `#[environment]` on an `unfair` proc: the world outside. It may stop between its steps but not
  inside one, so each lock it takes it releases in the same step. Effects' `SPEC_env` is one.
- `unfair`: no fairness.
- `dormant`: does not run until a `start`.
- `mailbox<M>`: the thread receives `M`. With `reply R`, `from` binds a `Pid<R>` and every sender
  must itself receive `R`. Without it, `from` binds a `Sender`, which compares and hashes but
  cannot be sent to.
- Disciplines are v2's. The default is FIFO per sender.

**Actions that `fair` can name:** a proc set or member (`worker`, `worker[0]`), a label
(`worker.cs`), a branch of a named `choose` (`node.work`), and a mailbox's environment actions
(`receiver.deliver`, `receiver.lose`, `receiver.duplicate`). Without a `fair` item, each proc is
weakly fair and receiving from each sender is strongly fair, as in v2, and every liveness verdict
prints the list.

### Statements and expressions

These are legal in any function body, not only in a `proc`, except where noted.

```
atomic      := "load" [order] place ["until" "|" IDENT "|" expr]
             | "store" [order] place "=" expr
             | "swap" [order] place "=" expr
             | "fetch" [order] place fetch_op expr
             | ("cas" | "cas_weak") [order] place ":" expr "=>" expr
             | "fence" [order]
fetch_op    := "+=" | "-=" | "&=" | "|=" | "^="
order       := "@" ordering ["/" ordering]
ordering    := "relaxed" | "acquire" | "release" | "acqrel" | "seqcst"
place       := (IDENT | "self") {"." IDENT | "[" expr "]"}

lock        := "lock" IDENT "=" place ["until" cond] block
acquire     := "acquire" IDENT ["(" expr ")"] ["for" expr] block ["else" block]   (a `Semaphore`, S6; `for D`: gives up after D ticks)
receive     := "receive" "{" {arm} [timeout] "}"
arm         := pattern ["from" IDENT] ["if" expr] "=>" block | defer
send        := "send" "to" expr ":" expr ";"
choose      := "choose" "{" {IDENT "=>" block} "}"
aux_stmt    := "aux" block | "aux" "let" pattern [":" type] "=" expr ";"
label       := "label" IDENT ";"
goto        := "goto" IDENT ";"
start       := "start" IDENT ["[" expr "]"] ";"

loop        := ("while" cond | "loop" | "for" pattern "in" cond) {loop_clause} block
loop_clause := ("invariant" | "measure") antt
quantifier  := ("forall" | "exists") (IDENT "in" cond | message "in" seen) block
              | seen "(" message ")"                    // docs/syntax.md, "Claims about messages"
seen        := "sent" | "received" | "waiting"
message     := path [fields] ["from" IDENT ["[" expr "]"]] ["to" IDENT ["[" expr "]"]]
```

| Form | Value | Interleaves | Meaning |
|---|---|---|---|
| `load x` | `T` | yes | Reads an atomic. With `until \|v\| COND`, the thread is disabled until `COND` holds of the value. |
| `store x = e` | `()` | yes | |
| `swap x = e` | `T`, the old value | yes | |
| `fetch x += e` and the other four | `T`, the old value | yes | One read-modify-write. |
| `cas x: old => new` | `Result<T, T>` | yes | `Err` carries the value seen. `cas_weak` may also fail with the value equal to `old`. |
| `fence` | `()` | yes | A `seqcst` fence; `fence@order[.scope];` sets ordering and optional GPU scope (`fence @scope;` is deprecated). |
| `lock g = m { .. }` | the block's | at acquire | `g` is `&mut` to the data, for the block only. With `until`, waits until the lock is free and the condition over `g` holds. Every exit from the block unlocks. |
| `acquire lanes { .. }`, `acquire lanes(k) { .. }` | | at acquire and at release | Waits until `k` (default 1) units of the `Semaphore` are free, takes them for the block, and gives them back at its end. The block may not `break`, `continue` or `return` out of it. |
| `receive { .. }` | the arm's | yes | Selective receive, as v2. Legal only inside a `proc` or `machine`. |
| `send to p: m;` | | no | Moves `m` into `p`'s mailbox. Legal only inside a `proc` or `machine`. |
| `choose(lo..hi)` | `T` | no | A library function. Every value is explored. |
| `choose { a => { .. } b => { .. } }` | | no | Every branch is explored, and each is a named action. |
| `aux { .. }`, `aux let` | | no | Model-only code. `announce(e)` is a library function callable only here. |
| `label NAME;` | | yes | Names a point for `worker[i].at(NAME)`, and the points past it for `worker[i].after(NAME)` ([syntax.md](syntax.md#properties)). |
| `goto STATE;` | | no | In a handler: the machine's next state. |
| `start worker[k];` | | no | Starts a `dormant` thread, whose first step comes after what its starter did before the `start`. Starting one twice is an assertion failure. |

**Changes that follow from running MIR.** The fork's explorer interprets the MIR of the real
program, so v2's lowering limits go: a `let` needs no type, `match` and `if let` may contain
interleaving points, a `lock` body may `break`, `continue` and `return`, and a pattern's bindings
may be `mut`.

**Orderings.** No `@` means `seqcst`. `cas` takes `success/failure`; with one ordering the failure
ordering is the strongest load ordering it implies. An ordering is syntax, so it is always a
compile-time constant. `Atomic<T>`'s methods in `.rs` modules are the same operations, and an
ordering there that is not a constant path is an error.

### Schedule costs

In predicates (including action guards) and spec action bodies:

```text
cost     := ("depth" | "work") "!" "(" schedule ")"
schedule := scalar | ("series" | "parallel") "(" schedule "," schedule ")"
          | "fanout" "(" scalar "," scalar "," schedule ")"
scalar   := u64 name | decimal u64 literal
# In the first two positions of fanout also allow parentheses and + - * / %.
```

A leaf costs its value in both measures. `series` adds both costs. `parallel` starts
both children together and joins them: add work but take the larger depth.
`fanout(n, w, child)` runs `n` identical copies in batches of at most `w`, joining
before starting the next batch. Multiply child work by `n` and child depth by
`ceil(n / w)`. Zero copies cost zero. For example, with five jobs and two lanes,
`depth!(series(1, fanout(5, 2, parallel(1, 2))))` is 7 and `work!` is 16.

For example `fanout((n + 1) * 2, w - 1, 3)` computes both inputs. The constructors are contextual, not new function
names. Nest at most 64 levels. Both measures require positive width even for zero
copies: literal zero is invalid, and a computed zero is a division error. Children are
evaluated even for zero copies. Costs use ordinary `u64` overflow checks and proof
conditions; ceiling division never needs `n + w - 1`. These expressions describe a
plan, not a scheduler. Replay can compare action outputs, not infer actual overlap
from timestamps. See [schedule.dg](../examples/schedule.dg). For actual dependencies,
exact work and a lower bound on utilization use [plan and executor](plans.md).

### Contextual words

None of these is a keyword. Each is an identifier tested with `at_word`, as `shared` is in the
fork today. "Anywhere" means the test is safe in every dialect, because the token sequence is not
valid Rattle. "`.dg` only" means the sequence is a valid, if useless, Rattle expression statement
(a struct literal), so the test is made only in the Danger dialect.

| Word | Test | Where |
|---|---|---|
| `shared`, `aux`, `param`, `variant`, `proc`, `machine`, `invariant`, `transition`, `property`, `spec`, `refines`, `monitor`, `expect` | word, then an identifier | item start, anywhere |
| `fair` | word, then the word `weak` or `strong` | item start, anywhere |
| `model` | word, then `{`, or an identifier and `{` | item start, anywhere |
| `load`, `store`, `swap`, `fetch`, `cas`, `cas_weak` | word, then an identifier, `self` or `@` | expression start, anywhere |
| `fence` | word, then `;` | statement start, `.dg` only |
| `lock`, `label`, `goto`, `start` | word, then an identifier | statement start, anywhere |
| `send` | word, then the word `to` | statement start, anywhere |
| `aux` | word, then `let` or `{` | statement start; `aux let` anywhere, `aux {` `.dg` only |
| `receive`, `choose` | word, then `{` | statement or expression start, `.dg` only |
| `forall`, `exists` | word, then an identifier, then `in` | expression start, anywhere |
| `until`, `leads_to`, `within`, `from`, `when`, `observes`, `level`, `reply`, `after` | word, at a point where an expression or type has just ended | inside a Danger form |
| `invariant`, `measure` | word, then `{`, after a loop's head | loop clause, anywhere |
| `clock`, `condvar`, `pool`, `task`, `job`, `events`, `callback` | word, then an identifier or `;` | item start, `.dg` only ([host.md](host.md)) |
| `cell`, `anchor` | word, then an identifier | item start, `.dg` only ([host-emit.md](host-emit.md)) |
| `stop` | word, then an identifier and `;` | item start, `.dg` only ([host-emit.md](host-emit.md)) |
| `release` | word, then a declared anchor | statement start, `.dg` only |
| `sleep`, `wait`, `notify_one`, `notify_all`, `schedule`, `deactivate`, `activate`, `activate_and_schedule`, `submit`, `join`, `fire` | word, then `for` or a declared host object | statement start, `.dg` only |
| `daemon`, `unfair`, `dormant`, `idle`, `mailbox`, `var`, `state`, `start`, `hot`, `entry`, `on`, `defer`, `action`, `always`, `eventually`, `constraint`, `weak`, `strong`, the orderings, the disciplines, the verdicts | word | inside a Danger form whose grammar is not Rattle's block grammar |

`ghost`, `requires`, `ensures`, `else`, `in`, `for`, `if`, `let`, `self` are Rattle keywords and
keep their meaning. Three v2 forms could not meet the two-token rule and changed:
- `send EXPR to TARGET` began with an arbitrary expression, so `send (a, b) ..` was a call until
  the parser found `to`. Now `send to TARGET: EXPR;`.
- `announce EXPR;` had the same fault. Now a function, `announce(e)`.
- `cas S, old, new` and the `fetch_*` family used commas, which end an argument:
  `f(cas x, a, b)`. Now `cas x: a => b` and `fetch x += v`.

`~>` needs a `~` token, which Rattle's proved lexer does not have. `leads_to` costs no lexer
change.

## Safety rules

Every Danger construct is safe code. The places that need `unsafe` are listed in S9.

**S1. Shared state.** `shared` requires `T: Sync`. An atomic is touched only by the atomic forms.
A `Mutex`'s data is reached only through the name a `lock` binds, whose borrow ends with the
block. `static mut` does not exist.

**S2. Locals and moves across interleaving points.** An interleaving point is not a suspension.
A proc is a thread, its locals never leave it, and the borrow checker treats `load`, `lock` and
`receive` as ordinary expressions. Locals need not be `Send`: an `Rc` held across a `receive` is
legal. Moves, borrows of locals and drops are both-movers and are invisible to other threads.

**S3. References across `receive` and `lock`.**
- A borrow of a local may be held across any interleaving point.
- A lock's guard name cannot escape its block, so no reference to protected data outlives the
  lock.
- A `receive` inside a `lock` body is legal for a lock with no level, and the checker reports the
  deadlock if there is one. Under a leveled lock it is a compile error, with every other blocking
  form (S6).
- Messages are `Send + 'static`. A message holds no borrow, so no reference crosses threads
  through a mailbox.

**S4. Messages are linear.**
- `send` moves its message.
- A matching arm owns the message. If the type is linear, the arm must consume every linear
  field, as a Rattle `match` must. `Msg::Stale { .. } => {}` compiles only if the fields it skips
  are `Drop`.
- `mailbox(lossy)` requires `M: Drop`: the network drops the value. `mailbox(duplicating)`
  requires `M: Clone`: the duplicate is a clone made at delivery.
- A linear message that can never be received is a `leak` verdict in `danger check`: one queued
  at a thread that has finished, or deferred in a state the thread never leaves, at termination or
  quiescence. Natively such a message is leaked without running anything, under both backends.
  This matches Rattle, where linearity forbids forgetting a value by accident and does not forbid
  a leak through a queue.
- A message that no arm handles is an assertion failure, as in v2.

**S5. `Send`, `Sync` and identity.** `Pid<M>` and `Sender` are `Copy`, `Send` and `Sync`. `aux`
state needs neither `Send` nor `Sync`, because the model runs one step at a time and native builds
have no `aux` state. A proc body captures only globals and its index.

**S6. Leveled locks.** `shared a: Mutex<T> level 2 = ..;` makes `a` a `Mutex<T, Leveled>` at level
2, and the compiler writes the ghost argument that Rattle wants in `proofs/Invariants.antt`.
- A `lock` nested in a `lock` must take a strictly lower level. The levels are constants, so this
  is a compile error and not a proof goal.
- While a leveled lock is held, the thread may not `receive`, wait with `until`, take a lock with
  no level, or call a function that is not total.
- A program whose locks all have levels cannot deadlock on locks, at any size. `danger check` uses
  that fact to treat a nested acquisition as part of its step.

**S6 for a host's locks.** A model of a server's own threads needs three more facts, each checked
when it compiles, and a tie to the C++ (`danger locks`, [cli.md](cli.md#host-locks-order-blocking-requests-and-a-c-trace)).
- **Arrays.** The elements of a leveled array share its level, so one element is held at a time.
  `shared parts: [Mutex<T>; N] level 4 ascending = ..;` lets elements nest in ascending index
  order: the inner index must be evidently above the one held, as two literals, as `OUTER + K` with a
  literal `K > 0`, or inside an `if` whose condition has the conjunct `OUTER < INNER` (or
  `INNER > OUTER`), and no statement between may assign, bind again or lend mutably a name either
  index reads. Anything else is a compile error that says which forms count. A rule that decides
  more (a proof goal per nesting) would cost a solver call per lock; these forms cover the
  "lock two partitions in order" pattern of real servers.
- **Semaphores.** `shared lanes: Semaphore level 3 = 16;` and `acquire lanes(k) { .. }`. The wait
  for units is a leveled acquisition: legal under locks of higher levels, as a nested `lock` is,
  and the held units count as a held leveled lock for everything in the block: what it takes is
  lower, it may not `receive` or wait with `until`, and it may not take units of the same
  semaphore again (it would wait for itself). `k` above a constant capacity is a compile error.
- **Blocking effects.** `effect put(..) by S3.put blocking;` is a call that may take unbounded
  time in the host, though it is one step in the model. It may not be called while a leveled lock
  or a semaphore's units are held, unless that lock says `held across put "WHY"`: an exception,
  with its reason, that `danger check` and `danger locks` list. This is the part of the ban above
  that matters for a host (a Keeper or S3 request under a lock is the convoy and the stall); the
  general ban on non-total calls stays unchecked by the prototype (see below), because totality of
  a plain function is a proof obligation, not a property of the host. A `waits` effect is a wait in
  the model and stays banned under a leveled lock, with or without an exception.
- **Time under a lock.** In a model with a `clock`, `effect .. blocking for D` makes each call take
  up to `D` ticks, and the exception for it is the same `held across E`. `sleep for D` and a timed
  `wait CV .. for D` may wait under a leveled lock that says `held across sleep "WHY"`. A wait for
  the clock always ends: a timer is armed, and the clock holds only the host's leaf lock, so it adds
  no edge to the argument below, only time to the waits behind the lock.
- **Timed acquires.** `acquire lanes(k) for D { .. } else { .. }` waits at most `D` ticks for the
  units, then runs the `else` block. Its wait is the semaphore's leveled acquisition, ordered as
  `acquire` is; a release wakes it at once.
- **A join under a lock.** `join POOL` while leveled locks are held waits for POOL's jobs, so it is
  legal only when every lock a job of POOL takes is leveled and strictly below every lock held, and
  a job waits for nothing but such locks (a semaphore's units) and the clock (with `held across
  sleep` or `held across E` on each held lock, as if the joiner held them across the job's waits).
  The join's key then sits just below the held keys and above every key the jobs take. Anything
  else is a compile error that names the job's statement. An untimed `wait`, `deactivate`, and a
  `join` whose jobs break these rules stay banned under a leveled lock.

Why no deadlock, for any size. Give each acquisition the key `(level, -index)`, with index 0 for
a lock that is not an element and for a semaphore, ordered lexicographically. The rules above make
the keys a thread holds strictly decreasing in the order it took them, and make it take only keys
below all it holds; a held key is never waited for again by its holder. Suppose a set of threads is
stuck, each waiting for a lock or for units. Take the waiter whose wanted key `w` is least. What
it wants is held by threads of the set (for a semaphore: enough units are out, since `k` is at most
the capacity), and each holds `w`, so each is waiting for a key below `w`: a contradiction. The
argument uses no bound on threads, elements or units. `proofs/src/LockRanks.antt` proves it:
`no_stuck_set` for the stuck set, and `short_means_held` for the step from "fewer than `k` units are
free" to "some thread holds units", given that free plus held units make the capacity.

`danger prove` uses that theorem. When every lock of a model has a level and every wait is for a
lock or for a semaphore's units (no `receive`, `lock .. until`, `load .. until`, `waits` effect or
dormant process), it reports `deadlock` as settled for any number of processes, elements and units,
citing `no_stuck_set`, and asks the solver nothing about it. A semaphore's units must fit its
capacity at every size: a literal at most a literal capacity, the capacity itself, or a capacity
param that a `constraint CAP >= K;` of the model bounds, which the verdict then names. Otherwise the
open `deadlock` says which line keeps the ranks from settling it. The free units of a semaphore and
the units each process holds make its capacity: `acquire` keeps a `__dg_holds_N` local of the
process true while it holds them, and the compiler adds `lemma LANES_conserved`, which says so, for
each semaphore whose units are constant. `danger prove` proves it and, from it, `*lanes <= CAP`,
with no lemma of the user's. A blocking effect is a step that always ends
in the model, so it adds no wait to the argument; its exception says only that the host may stall
behind it. A join under a lock (above) is a wait for a key below the held ones whose holders, the
jobs, wait only for lower keys or the clock, so the least waiter of a stuck set is still waiting for
something held by threads that wait for less. Not covered: starvation (a waiter overtaken forever; state it as a `property` with
fairness, or bound it with `W overtaken by E at most Y until D`, [host.md](host.md#progress-for-every-length-of-run)), an unleveled lock (outside the rules), and what the host does that the model does not
say (the trace replay checks a run of it).

**S7. `aux` code.**
- It may read any state and write only `aux` state. No real assignment, branch, loop bound or
  panic may depend on an `aux` value.
- It must terminate. A failed `assert!` in `aux` code is a violation. Fuel exhaustion is an
  error. Neither prunes the search.
- It reads real state by snapshot and borrows nothing, so it cannot make real code fail to
  borrow-check. Type inference, layout and borrow checking of real code are computed with `aux`
  code removed.
- It belongs to the most recent interleaving operation its thread executed, and runs atomically
  with it. A read of an atomic from `aux` code or from a predicate sees the latest write in the
  explorer's global order, whatever the memory ordering of the program's own reads.

**S8. Panics.** A panic aborts the process by default under both backends: no destructor runs, no lock is
poisoned, and no linear value is consumed. Opt in to unwinding with `#![panic(unwind)]` (see
[unwinding.md](unwinding.md)). In the model a panic is a terminal failure state unless caught inside an
unwind crate. A `#[total]` proc cannot panic.

**S9. Where `unsafe` is needed.**
- A cell of non-atomic data inside a `Sync` type, such as the payload slots of a generic
  lock-free queue. The exclusivity of each access is the algorithm's invariant, which no type
  system states. In a proved build this takes a separation-logic proof. In `danger check` every
  access to such a cell is tracked, and two conflicting accesses not ordered by the memory model
  are a `race` verdict.
- `unsafe impl Send` or `Sync`, raw pointers, and foreign functions, as in Rattle.

Nothing else in this page needs it.

**S10. Predicates.** An `invariant`, `transition`, `property`, `refines` map, spec action or
monitor handler is not code in a thread. It reads `shared` and `aux` globals, proc locals as
`worker[i].name`, `at`, `done` and `enabled`, and a monitor's `var`s. It asks about messages with `sent`, `received` and `waiting`. It
may call only functions that do not interleave and do no IO. A `transition` sees only `shared`
and `aux` state.

### Contracts, totality and loops

- **A handler's clauses** are Rattle's, over the machine's `var`s as if they were fields behind
  `&mut self`: `promised.old`, `promised.new`. A `proc`'s clauses are over its index and params.
  Rattle proves them for every input.
- **A machine law**, `ghost NAME: { P };`, is a Rattle type invariant on the machine's `var`s.
  Each handler proves it on exit and may assume it on entry.
- **Loop clauses**, `invariant { P }` and `measure { n }`, are sugar for the loop's fields in
  `proofs/Invariants.antt`. A loop may still be answered there.
- **`#[total]`** on a proc, machine or handler means: no panic; every stretch of code between two
  interleaving points terminates; every lock it takes has a level; and every `receive` handles
  every variant of its message type without a guard, or has an arm with none. It does not mean
  the thread finishes: a daemon can be total. This is the proof form of the reduction theorem's
  step-termination obligation, which the checker otherwise enforces with fuel.

### Beyond the bounds

What holds for every size, and by what means:

| Fact | Means | Tier |
|---|---|---|
| No data race on plain memory, no use after free | Borrow checker, `Send`/`Sync` | proved |
| No overflow, bad index or lossy cast aborts | Rattle proof, or else the check stays | proved, else checked at run time |
| Handler and function contracts, machine laws | Rattle clauses | proved |
| No deadlock among leveled locks, `ascending` arrays and semaphores | Levels, `LockRanks.antt`, `danger prove` | proved |
| Steps terminate, no panic | `#[total]` | proved |
| A global invariant | `#[inductive] invariant` | checked, and proved when its goals are answered |
| Everything else: temporal properties, refinement, monitors | `danger check` | checked within the model |

`#[inductive] invariant I` does two things. `danger check --inductive` tests `I ∧ step ⇒ I'` from
every state satisfying `I` within the bounds, which finds a counterexample to induction cheaply.
A proved build generates one goal per interleaving operation that writes `I`'s footprint, plus one
for the initial state, in the crate's `needs`. When all are answered, the verdict prints `I` as
proved for all values of the params. The body of such an invariant may call only total functions
whose `ensures` defines their result, since a clause cannot call Rattle code. This is the least
certain part of v3: see [risk 2](#risks-and-open-questions).

## Dual backend semantics

### The pipeline

```
.dg ─ parse ─ resolve ─ typeck ─ lower ─ MIR⁺ ─ borrowck ─┬─ strengthen ─ Rattle dev / O3 (x86-64 / ARM64)
                                                          ├─ LLVM backend (any target)
                                                          └─ explorer (danger check)
```

- **MIR⁺ is Rattle's MIR with one addition:** a `relaxed` ordering on atomic accesses, defined in
  `logic/semantics/machine/History.antt` beside acquire and release.
- **`strengthen` is a MIR-to-MIR pass outside `compiler/backend`.** It rewrites `relaxed` to
  acquire or release. Rattle's backends then see only the MIR they already prove, keeping backend
  diffs minimal and gated off on default builds.
- **The LLVM backend is a new crate beside Rattle's.** It reads the same borrow-checked MIR⁺ and
  writes LLVM bitcode, which `opt`, `llc` and `lld` turn into a binary as external tools. The
  compiler stays a Rattle program with no foreign code linked in.
- **Release with LLVM compiles the whole program, the standard library included, from MIR.** It
  shares no objects with Rattle's backends, so it needs no shared ABI.

A better alternative was considered and rejected: emitting Rust for `rustc`, as the prototype does.
It gets LLVM and every target at once, but Rust's meaning is not Danger's (release builds wrap on
overflow, the borrow checker is a different one, linear types are lost) and the build would depend
on `rustc` again.

### Atomics and memory orderings

Danger exposes the five orderings, models them, and never strengthens them in the meaning.

| Source | MIR⁺ | Rattle backends | LLVM |
|---|---|---|---|
| `seqcst` (default) | SeqCst, the shared global view | as today | `seq_cst` |
| `acquire`, `release`, `acqrel` | acquire, release: Rattle's view semantics, unchanged | as today | `acquire`, `release`, `acq_rel` |
| `relaxed` | relaxed: a load reads any write not older than the thread's view of that location, and joins nothing; a store carries no view | strengthened by the pass above | `monotonic` |

**Why a dev build may be stronger.** Every run under acquire and release is a run under relaxed.
A strengthened build narrows the envelope, which principle 1 allows. The cost is that a native
test on x86-64 cannot show a bug that needs a weak behavior. Only the explorer shows those, and
every `danger test` on a program with a weak ordering prints that native runs on this backend do
not exercise it.

**How the checker explores weak orderings.**
1. **Robustness first.** During sequentially consistent exploration the explorer decides whether
   every weak behavior of the program is also a sequentially consistent one (Lahav and Margalit,
   PLDI 2019; Margalit and Lahav, POPL 2021). If so, the program keeps Lipton reduction, the
   stateful engine and liveness checking, and the weak orderings cost nothing to check.
   Lipton reduction for the coarse steps is proved in `proofs/src/Reduction.antt` (`reduction`),
   with its remaining gaps listed in `proofs/README.md`. Most
   code that publishes with `release` and reads with `acquire`, and most code that uses `relaxed`
   for data that another operation already orders, is robust.
2. **View exploration otherwise.** For a program that is not robust, the explorer runs the view
   semantics directly: each location keeps the writes some thread may still read, each thread
   keeps its view, and a weak load branches over the writes it may return. Timestamps are
   canonicalized by rank so that states compare. This runs at fine atomicity and checks safety
   only.
3. **Liveness needs robustness.** A `property` on a program that is not robust is refused, with
   the access that breaks robustness named. The fix is a stronger ordering at that access, or
   `#[model(havoc)]` on a location such as a statistics counter, whose loads then return any
   value ever stored there, in any order. "Any value" of the type would be wrong: a counter that
   only counts up would read as `u64::MAX`, and every check that depends on it would fail for a
   reason the program does not have.

**No load buffering, by construction.** The view semantics has no promises, so it forbids a
thread reading a value that depends on its own later store. Danger defines `relaxed` that way, as
RC11 does, and every backend must emit code that keeps it so.
- **On x86-64 nothing is needed:** TSO never reorders a load after a later store.
- **On AArch64 it does not hold by itself.** `proofs/src/LoadBuffering.antt` checks the
  load-buffering test against the ARMv8 axiomatic model (Pulte et al., POPL 2018):
  - plain loads and stores allow the outcome;
  - so does a dependency in only one thread;
  - a dependency in each thread, acquire loads, or release stores each forbid it.

  LLVM lowers a `monotonic` load and store on AArch64 to a plain `ldr` and `str`, so LLVM's
  `monotonic` is weaker than Danger's `relaxed`.
- **The LLVM backend therefore emits a Danger `relaxed` load on AArch64 as an LLVM `acquire`
  load:** `ldapr` where the target has RCpc (ARMv8.3), `ldar` otherwise. Relaxed stores stay
  `monotonic`. This narrows behavior, which principle 1 allows, and costs little on cores with
  `ldapr`.
- **Other weakly ordered targets** (POWER, RISC-V) need the same proof before they are supported.

**Proofs and `relaxed`.** Rattle's program logic reasons about acquire and release. Until it has
rules for relaxed accesses, a function containing `@relaxed` is outside the proved fragment: it is
checked, not proved, and the verdict says so. Functions that use only `seqcst`, `acquire` and
`release` keep their proofs under both backends, because both implement exactly the semantics
the proofs are about.

### Overflow, bounds, casts and floats

Overflow follows Rust's rule. It is a program error, which a build may report by panicking or
let wrap:

- Default and dev builds panic.
- `danger build --release` wraps, exactly as `rustc -O` does.

The front end decides, so every backend compiles the same MIR. Without debug assertions, the
fork's elaborator makes the Rust dialect's operators wrap; `--release` passes
`--no-debug-assertions` for the program and builds the standard library the same way. The library
is Rattle-dialect, so its integer `sum` and `product` still panic on overflow in release, where
Rust's wrap; that waits on a lemma ([llvm-backend.md](llvm-backend.md)). `danger check` always
checks. A reachable overflow is the verdict `OVERFLOW`, with a counterexample, in every mode. So a
program the checker passes relies on neither panicking nor wrapping.

| Operation | Meaning | Default and dev builds | `--release` builds | LLVM |
|---|---|---|---|---|
| `a + b`, `-`, `*`, unary `-` | The exact result; an overflow is a program error | Check, then `user_abort` | The wrapped result | Default builds: the check, then a plain operation. `nsw`/`nuw` wait on a lemma that LLVM's poison arises only where MIR faults. Release: plain `add`, `sub`, `mul`. |
| `a << b`, `>>` | The shifted value; an amount of at least the width is a program error | Check | The amount modulo the width, as Rust. A 128-bit amount keeps its low 64 bits first | The same as the MIR |
| `/`, `%` | The quotient; dividing by zero, or the least value by -1, is `user_abort` | Check | Check, as in Rust | Check |
| 128-bit `+ - *` | As above | Check | `+`, `-` and unary `-` wrap, as Rust's do. `*` still calls the library's checked method, which Rust's rule also allows | Plain `add` and `sub` on `i128`; `*` through the library's helper |
| `a[i]` | The element, or `user_abort` | Check | Check, as in Rust | Check. Never `inbounds` beyond what the check establishes. |
| `wrapping_add`, `saturating_add`, .. | As named | MIR's wrapping intrinsics | The same | Plain `add`, `llvm.sadd.sat` |
| An operator whose goal has a checked proof | The exact result | Check removed | Check removed | `nsw`/`nuw`/`inbounds` and range metadata may come from the proved fact |
| Float `+ - * /`, `sqrt` | IEEE 754 binary, round to nearest even | As today | As today | No fast-math flag, no contraction, no x87 |
| A NaN result | Some NaN; payload and sign unspecified | Any | Any | Any. The checker uses one canonical NaN and reports a program whose branch or stored bits depend on the payload. |
| `min`, `max` on two zeros | The first | As today | As today | A helper with that result, not `llvm.minnum` |
| `mul_add`, `%` on floats | MIR's definition | Proved helpers | Proved helpers | The same helpers compiled from MIR, or the runtime's exact `fmod`; never the platform's `libm` |
| 128-bit division, 128-bit integer to float | MIR's definition | Proved helpers | Proved helpers | `udiv`, `sdiv` and `uitofp` on `i128`, which call compiler-rt's builtins, compiled from vendored source (trusted) |
| Float to integer `as` | Saturates | As today | As today | `llvm.fptosi.sat` |

Why two meanings: Jack's rule is that a release binary's speed is never traded away. Always-on
checks made `bench/collatz.rs` 1.52 times as slow as under `rustc -O` (`docs/llvm-backend.md`). The checker keeps the
guarantee where it costs nothing at run time: before a program is built.

### Panics and aborts

By default both backends abort. With `#![panic(unwind)]` (or Cargo `panic = "unwind"`), a panic
unwinds across Rattle's native x86-64/ARM64 backends and the LLVM backend
([unwinding.md](unwinding.md#ask-for-unwinding)). MIR defines five kinds of abort: `user_abort`,
stack, heap, types and tables. The LLVM runtime must report each kind as Rattle's runtime does,
with the same message on standard error and the same way of dying, so that a test harness cannot
tell the backends apart. When a resource abort strikes is in the envelope: MIR already says each
may strike at any point that reserves the resource.

### Generics

Generic code means what MIR says: a function that takes types, constants and witnesses as
arguments. Specializing it is an optimization under both backends.

- **Rattle dev** specializes within a fuel budget and otherwise passes witness tables.
- **LLVM** monomorphizes every instantiation it can enumerate, and compiles the rest through
  tables with its own runtime for them. It must not reject a program that Rattle's backends
  accept: polymorphic recursion and types that grow at run time fall back to tables, and abort
  with `type_overflow` at the same depth, since the depth limit is part of the build's settings.
- **Nothing observable may depend on which was chosen.** Function-pointer equality and type ids
  are already restricted by Rattle for this reason.
- **Nothing in the grammar forces either.** A `param` cannot reach a type. An ordering is not a
  type parameter. A `proc` set's size is a value.

### `asm fn`, contracts and proofs: what an LLVM build trusts

| | Rattle backend, proved build | LLVM build |
|---|---|---|
| Source to MIR | Trusted front end | The same |
| Contracts, safety, `#[total]`, levels | Proved about MIR | The same proofs, about the same MIR |
| MIR to machine code | Rattle's backend theorem | **Trusted:** the MIR-to-LLVM lowering, LLVM, `lld` |
| `asm fn` on its own processor | Verified machine code | The same bytes, emitted as a naked function |
| `asm fn` elsewhere | The reference body, and the verdict says so | The reference body, compiled by LLVM |
| Proof-licensed facts | Used by O3 | Used as `nsw`, `inbounds`, `noalias`, ranges, only where the proof was checked in this build |
| Model verdicts | About MIR⁺ | About the same MIR⁺ |

A verdict names its backend. "Proved, Rattle O3" carries Rattle's theorem to the executable.
"Proved, LLVM" carries it to MIR and names the trusted translation. The user picks per build; the
proofs and the model results are the same artifacts either way.

### What the LLVM path must guarantee

1. **Core equality.** For every MIR function without threads, the same result bits or the same
   abort kind as the MIR interpreter.
2. **Envelope refinement.** Every concurrent behavior is one that MIR⁺'s machine allows.
3. **No undefined behavior beyond MIR's and Rust's aliasing rules.** No `nsw`, `nuw`, `exact`,
   `inbounds`, `noundef`, `dereferenceable` or `unreachable` except from a check in the same
   function or a proof checked in this build. `noalias` follows Rust's rules for reference
   parameters, as the ledger row on `noalias` says, so `unsafe` code must obey Rust's aliasing
   rules (Tree Borrows), which neither MIR nor the checker enforces.
4. **Atomic order is kept.** No atomic load moves after a later atomic store.
5. **Layout is the front end's.** Field order, size, alignment and niches come from MIR's layout
   rules for the target, never from LLVM's defaults.
6. **Float discipline** as in the table above.
7. **Abort discipline** as above, including stack overflow through probes.
8. **Target refusal.** A program that uses an atomic wider than the target has, an `asm fn` with
   no reference, or a system call the target lacks is rejected for that target at build time.

### Testing that the backends agree

1. **MIR differential fuzzing.** Random sequential MIR functions run on the interpreter, Rattle
   dev, Rattle O3 and LLVM on each target. Results and abort kinds must match bit for bit.
2. **The examples' native runs.** Each of the six examples prints a deterministic summary, such
   as the consumer's checksum. Every backend and target must print the same lines for every
   variant that passes.
3. **Replay.** Each counterexample from `danger check`, and a sample of passing schedules, is
   replayed on each backend under the controlled scheduler. The sequence of visible events must
   equal the model's.
4. **Conformance.** Free-running binaries from each backend log their visible events, and
   `danger conform` checks each log is a behavior of the model.
5. **Litmus tests on real hardware.** A suite of small weak-memory programs runs on AArch64 and
   RISC-V machines. Every observed outcome must be one the explorer allows, and no outcome the
   semantics forbids, load buffering first among them, may ever appear.
6. **The compiler as a test.** The compiler built by LLVM must emit the same bytes as the
   compiler built by Rattle O3, when both compile the compiler with the Rattle backend.

### The tight loop

**Budget.** A one-body edit to a running dev binary in 100 ms, which is Rattle's stated goal and
has no published measurement. Danger's own allowance inside it is noise: a crate with its Danger
items present must build within 5% of the same crate with them stripped, asserted by a benchmark
in CI.

| Construct | Threat | Rule that removes it |
|---|---|---|
| Predicates, specs, monitors, `aux`, `expect` | Type-checking them on every edit | Skipped by brace matching in a build. Checked on the spec lane, which never gates the binary. |
| `machine` | One large function per machine | Each handler lowers to its own function. An edit recompiles one handler. |
| `param`, `variant` | A rebuild per model or per variant | Values at start-up in model builds. One compiled model serves every `expect`. |
| `param` in an array length | A type that depends on a model | Only in `shared`, `aux` and local array declarations, which lower to a length fixed at start-up. |
| `load .. until` | Knowing whether any waiter exists, to wake it | The meaning is the same with or without a wake-up. `#[wake]` on the `shared` item makes stores wake sleepers; it is advice read from the item, not from its uses. |
| Mover classes, footprints, robustness | Whole-program analysis | Computed only by `danger check`. |
| Proofs, `#[inductive]`, `#[total]` | AnTT on the build path | Dev builds run `--unproved`. Checks that a proof would remove stay in, so the meaning is unchanged. |
| Weak orderings | A second compile for the strong form | `strengthen` is a function-local rewrite. |
| The LLVM backend | Seconds to minutes | Never used by the dev loop on x86-64 Linux. |

The dev loop runs natively on x86-64 Linux and AArch64 (Linux and macOS). On any other host a
dev build is LLVM at `-O0`, which is not inside the budget.

### What stays out of the grammar

| Feature | Where it lives | Why |
|---|---|---|
| Layout: `repr(C)`, `repr(align(N))` on types, `#[align(N)]` on `shared` items, packing, field order | Attributes, resolved by the front end into MIR's layout | Layout is meaning, but it is a property of a type, and both backends receive it finished. |
| SIMD | `Simd<T, N>`, MIR's vector type | Lane semantics are in the core. LLVM may also vectorize loops, since it may not reassociate floats. |
| Processor-specific code | `asm fn` with a reference body | The reference is the meaning everywhere. |
| Prefetch, branch hints, inlining, specialization, profiles | Attributes and library functions | Advice. A backend may ignore them. |
| Specialized impls that behave differently | Not offered | A generic function must mean one thing at every type. |

## Strictly better: the ledger

"Strictly better" is not reachable on every row today. Each row says who is ahead under v3 and
what closing the gap takes.

### What Rust has

| Rust's advantage | v3's answer | Standing |
|---|---|---|
| LLVM's optimizer | The LLVM backend, plus facts no Rust compiler has: a proved range, a proved non-overflow, a proved bound. | Equal on unproved code, except where rustc's `inbounds` on place projections lets LLVM vectorize a slice loop (`bench/generic_dispatch.rs`), which waits on a lemma. Ahead where proofs exist. |
| `noalias` from `&mut` | Rust's rules, as rustc emits them: `noalias` on a `&mut T` or `&mut [T]` parameter, and `noalias readonly` on a `&T` or `&[T]` whose `T` has no `UnsafeCell`, with `align` and, for a thin reference, `dereferenceable`. The price: `unsafe` code must obey Rust's aliasing rules (Tree Borrows), which neither MIR nor the checker enforces. MIR erases thin references to `NonNull`, so their kind travels in the `.references` file that `rattle mir` writes beside the MIR ([llvm-backend.md](llvm-backend.md), "Calls and ABI"). Closures, coroutines and drop glue get none. | Equal, except for closures' and coroutines' thin-reference parameters. |
| Many targets | LLVM for code. The runtime and `os` layer are x86-64 Linux system calls and must be ported per target. | **Behind** until ported. AArch64 Linux first, then RISC-V, then macOS. |
| `Relaxed` and weak orderings | Five orderings in the grammar, explored by the checker, emitted exactly by LLVM. | Ahead of both: Rust cannot check them, Rattle strengthens them. |
| Unwinding, `catch_unwind` | A panic aborts unless the program asks for unwinding, which Rattle's native x86-64/ARM64 backends and LLVM build ([unwinding.md](unwinding.md#ask-for-unwinding)). | Equal for a program that asks. Native Rattle backends also issue strict-barrier verdicts for `#![panic(unwind)]` (`proofs/src/NativeUnwind.antt`); `panic = "unwind"` (`--unwind-as-rust`) and LLVM verdicts remain unproved. By default ahead in what can be verified: no poisoned locks, no half-run destructors. |
| Run-time checks | Rust's rule. Default and dev builds panic on overflow, and `--release` builds wrap, on every backend, so a release binary pays for no check that `rustc -O` skips. Bounds and division checks stay in every build, as in Rust. `danger check` reports any reachable overflow as `OVERFLOW`. | Equal to Rust in what a build does. Ahead in that the checker finds the overflows a release build would wrap. |
| Compile-time errors for oversized or recursive types | Inherited from Rattle: some abort at run time. LLVM monomorphization reports the ones it meets as warnings. | **Behind.** Closing it takes a front-end check for the non-generic case. |
| crates.io and Cargo | `.rs` modules are read as the Rust dialect, so vendored Rust source that avoids procedural macros, build scripts, `union` and `asm!` compiles. A `danger vendor` tool would resolve and lock dependencies, expand procedural macros and build scripts once with `rustc` at vendor time, and store the expanded source. Crates with `unsafe` come in unproved, and verdicts say so. | **Behind**, and it stays behind for crates that need unsupported language features. |
| Procedural macros, build scripts | Not on the build path, by design. Expanded at vendor time only. | Behind in convenience, ahead in build determinism and speed. |
| `static mut`, `union`, `repr(packed)`, `asm!`, `include_bytes!` | `shared` replaces `static mut`, and `asm fn` replaces `asm!` with verified code. The Rust dialect reads `static mut`, `include_bytes!`, `union`, `repr(packed)` and `repr(C)` enums on every backend, and `asm!` and `global_asm!` as trusted, LLVM-only assembly, which stops with a message on Rattle's backends. | Equal in what compiles. See [rust-reach.md](rust-reach.md#asm-reprc-on-enums-union-and-reprpacked). |
| Debug information | The LLVM path emits DWARF line and unwind tables if MIR statements keep their source spans, which I did not verify. The dev path has function names only. Panics carry their source location in the message under both. Counterexamples replay deterministically against the native binary. | Equal on LLVM if spans survive. **Behind** on the dev path. |
| Field reordering for size | A front-end layout rule, the same under both backends. | Equal once written. |
| Maturity, tooling, community | None. | **Behind**, and no design closes it. |

### What Rattle has

| Rattle's advantage | v3's answer | Standing |
|---|---|---|
| Proofs of user code | Kept. Clauses extend to handlers, machine laws and loops. | Equal, and ahead for concurrent code, which gets checked properties where proofs are out of reach. |
| A backend theorem | Kept for Rattle's backends. The LLVM path trades it for speed and targets, and says so in the verdict. | Equal by choice of backend. **Behind** on LLVM. |
| Linear types | Kept, and extended to messages. | Ahead. |
| Leveled mutexes | Kept, with levels in the source and nesting checked at compile time. | Ahead in ergonomics. |
| Named impls, trait laws, closure contracts, Polonius | Inherited unchanged. | Equal. |
| `#[total]` | Kept, and given a meaning for threads that never finish. | Ahead. |
| Verified `asm fn` | Kept. Portable through its reference body. | Equal. |
| MIR with formal semantics | Kept, and it becomes the model that `danger check` explores. | Ahead. |
| Fast compiles | Kept on x86-64 Linux, with the firewall rules above. | Equal there. **Behind** elsewhere. |
| A small trusted base | Larger: the explorer, the reduction theorem until mechanized, MIR⁺'s `relaxed`, the LLVM lowering. | **Behind.** Each item is named in verdicts. |

## What changes from v2, and why

| v2 | v3 | Why |
|---|---|---|
| `ghost NAME`, `ghost { }`, `ghost let` | `aux NAME`, `aux { }`, `aux let` | `ghost` is a Rattle keyword with two item forms already (`ghost { imports };`, `ghost NAME: { .. } = { .. };`). One word for proof text that never runs and for model code that does would be misread for the life of the language. `aux` is Owicki and Gries's word. |
| Operations on `shared` globals only | Operations on any place of atomic or lock type | A queue must be a type that can be instantiated twice. Globals-only made Danger a modeling notation and not a systems language. |
| SeqCst only | `@ordering` on each access | Fastest code on weakly ordered hardware, with one meaning. |
| `cas S, a, b` returning `bool`; `fetch_add` and four more words | `cas S: a => b` returning `Result<T, T>`; `fetch S += v` | Commas broke argument lists. The seen value is what a retry loop needs. Five words became one. |
| `send EXPR to TARGET`, `announce EXPR;` | `send to TARGET: EXPR;`, `announce(e)` | Two-token lookahead. |
| `lock M { }` rebinding `M` | `lock g = M { }` | The guard has a name and a scope the borrow checker sees. |
| `load S until COND` over the `let` name | `load S until \|v\| COND` | The condition no longer reads a name bound outside it. |
| One untyped mailbox per thread | `mailbox<M>`, `Pid<M>`, `reply R` | A send is type-checked. A request and its reply can be different types. |
| Messages copied freely | Linear messages with `leak` verdicts | Rattle's linearity, carried across threads. |
| `strong` modifier | `fair weak\|strong ACTION;` | Fairness on lossy links needs named actions. One mechanism. |
| `model { CONST = .. }` overriding `const` | `param` | A model must not change a type. |
| `cfg!(feature = "..")` | `variant NAME;` | Rattle's `.rt` files have no `cfg` but `test`, so that no condition can remove a contract. A variant is a value, so one compiled model serves every expectation. |
| `assert e;` | `assert!(e)` | Redundant with the macro. |
| `P ~> Q` | `P leads_to Q` | No `~` token in the proved lexer. |
| `let x: T` required across interleaving points; no interleaving in `match`; no `break` in `lock` | Removed. The prototype keeps the first where it cannot infer a type. | Limits of lowering to Rust text. The fork explores MIR. |
| `let` mutable by default | `let mut` | Rattle's rule, and Rust's. |
| `with { }` reserved for anchoring | Dropped | Anchoring by operation needs no syntax. |
| No contracts on Danger constructs | Clauses on procs and handlers, machine laws, loop clauses, `#[total]`, `level`, `#[inductive]` | Rattle's benefits. |
| Verdicts: pass, violates, assertion, deadlock | Adds `race`, `leak` | `unsafe` cells and linear messages. |

Still reserved, not in the v3 grammar: `prophecy`, `symmetric`, crash and restart with `durable`
state, nodes and links with `Wire` payloads, bounded mailboxes whose `send` blocks,
nondeterministic initial values, and fairness through `refines`.

## Paxos in v3

```danger
use std::collections::BTreeSet;

param ACCEPTORS: usize = 3;
param PROPOSERS: usize = 2;
param ROUNDS_FIRST: u64 = 50;
param ROUNDS_REST: u64 = 50;
// The model needs three ballots for the subtle bug: proposer 0 tries twice, proposer 1 once.
model { ROUNDS_FIRST = 2; ROUNDS_REST = 1; }

variant propose_own;
variant first_promise;

fn majority() -> usize {
    ACCEPTORS / 2 + 1
}

fn rounds_for(p: usize) -> u64 {
    if p == 0 { ROUNDS_FIRST } else { ROUNDS_REST }
}

fn own_value(p: usize) -> u64 {
    100 + p as u64
}

#[derive(Clone, Copy)]
enum Request {
    Prepare { ballot: u64 },
    Accept { ballot: u64, value: u64 },
}

#[derive(Clone, Copy)]
enum Reply {
    Promise { ballot: u64, accepted: Option<(u64, u64)> },
    Accepted { ballot: u64 },
}

fn chosen_by(votes: &BTreeSet<(u64, u64, usize)>) -> BTreeSet<u64> {
    votes
        .iter()
        .filter(|(b, v, _)| votes.iter().filter(|(b2, v2, _)| b2 == b && v2 == v).count() >= majority())
        .map(|&(_, v, _)| v)
        .collect()
}

aux votes: BTreeSet<(u64, u64, usize)> = BTreeSet::new();
aux chosen: BTreeSet<u64> = BTreeSet::new();

machine acceptor[a in 0..ACCEPTORS] daemon mailbox<Request, reply Reply> {
    var promised: u64 = 0;
    var accepted: Option<(u64, u64)> = None;

    start state Serving {
        on Request::Prepare { ballot } from proposer
            ensures monotone { promised.old ≤ promised.new }
        => {
            if ballot > promised {
                promised = ballot;
                send to proposer: Reply::Promise { ballot, accepted };
            }
        }
        on Request::Accept { ballot, value } from proposer
            ensures monotone { promised.old ≤ promised.new }
        => {
            if ballot >= promised {
                promised = ballot;
                accepted = Some((ballot, value));
                aux {
                    votes.insert((ballot, value, a));
                    chosen = chosen_by(&votes);
                }
                send to proposer: Reply::Accepted { ballot };
            }
        }
    }
}

proc proposer[p in 0..PROPOSERS] mailbox<Reply> {
    for round in 0..rounds_for(p) {
        let ballot = round * PROPOSERS as u64 + p as u64 + 1;
        for k in 0..ACCEPTORS {
            send to acceptor[k]: Request::Prepare { ballot };
        }
        let mut promises: usize = 0;
        let mut highest: Option<(u64, u64)> = None;
        let mut gave_up = false;
        while promises < majority() && !gave_up {
            receive {
                Reply::Promise { ballot: b, accepted } if b == ballot => {
                    promises += 1;
                    if first_promise {
                        if highest.is_none() { highest = accepted; }
                    } else if accepted > highest {
                        highest = accepted;
                    }
                }
                Reply::Promise { .. } | Reply::Accepted { .. } => {}
                else => { gave_up = true; }
            }
        }
        if !gave_up {
            let value: u64 = match highest {
                Some((_, v)) if !propose_own => v,
                _ => own_value(p),
            };
            for k in 0..ACCEPTORS {
                send to acceptor[k]: Request::Accept { ballot, value };
            }
            let mut acks: usize = 0;
            while acks < majority() && !gave_up {
                receive {
                    Reply::Accepted { ballot: b } if b == ballot => { acks += 1; }
                    Reply::Promise { .. } | Reply::Accepted { .. } => {}
                    else => { gave_up = true; }
                }
            }
            if !gave_up {
                aux { assert!(chosen.contains(&value), "proposer {p} learned {value}, which is not chosen"); }
                log!("proposer {p}: value {value} chosen at ballot {ballot}");
                break;
            }
        }
    }
}

invariant agreement: chosen.len() <= 1;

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

#[slow]
expect [] => pass;
expect [propose_own] => violates agreement;
expect [first_promise] => violates agreement;
```

What changed in the program, beyond spelling:
- The acceptor's and the proposer's messages are two types, so a proposer has no arm for a
  `Prepare` it can never be sent.
- `monotone` is proved by Rattle for every ballot, with no bound. The checker's `agreement` is
  checked for three acceptors, two proposers and three ballots.
- `ACCEPTORS` and `PROPOSERS` are params, so `MAJORITY` became a function: a `const` cannot read a
  param.
- Both message types are `Copy`. Neither mailbox is lossy or duplicating, so nothing required it;
  the proposer's catch-all arm does, since it discards messages.
- `promises`, `acks` and `value` carry types only because the prototype infers the type of a
  local that lives across an interleaving point from its initializer, and an integer literal or
  a `match` does not say. The Rattle fork infers them.

## The MPMC queue in v3

```danger
param CAP: usize = 1024;
param PER_PRODUCER: u64 = 2_000_000;
model { CAP = 2; PER_PRODUCER = 2; }
param PRODUCERS: usize = 2;

variant crossbeam_fix;
variant publish_first;

fn total() -> u64 {
    PRODUCERS as u64 * PER_PRODUCER
}

fn slot_of(pos: u64) -> usize {
    (pos % CAP as u64) as usize
}

fn item(producer: usize, n: u64) -> u64 {
    producer as u64 * 1_000_000_000 + n + 1
}

fn producer_of(item: u64) -> usize {
    ((item - 1) / 1_000_000_000) as usize
}

#[align(64)]
shared enqueue_pos: u64 = 0;
#[align(64)]
shared dequeue_pos: u64 = 0;
shared sequence: [u64; CAP] = |k| k as u64;
shared slot: [u64; CAP] = |_| 0;

aux completed_enqueues: u64 = 0;
aux dequeues: u64 = 0;
aux in_queue: Vec<u64> = Vec::new();
aux last_taken_from: Vec<u64> = vec![0; PRODUCERS];

proc producer[p in 0..PRODUCERS] {
    for n in 0..PER_PRODUCER {
        let value = item(p, n);
        let mut pos = load enqueue_pos;
        loop {
            let seq = load sequence[slot_of(pos)];
            if seq == pos {
                let claimed = cas enqueue_pos: pos => pos + 1;
                if claimed.is_ok() { break; }
            }
            pos = load enqueue_pos;
        }
        if publish_first {
            store sequence[slot_of(pos)] = pos + 1;
            aux { in_queue.push(value); completed_enqueues += 1; }
            store@relaxed slot[slot_of(pos)] = value;
        } else {
            store@relaxed slot[slot_of(pos)] = value;
            store sequence[slot_of(pos)] = pos + 1;
            aux { in_queue.push(value); completed_enqueues += 1; }
        }
    }
}

proc consumer {
    let mut received: u64 = 0;
    let mut checksum: u64 = 0;
    while received < total() {
        aux let must_find = completed_enqueues > dequeues;
        let mut result: Option<u64> = None;
        let mut pos = load dequeue_pos;
        loop {
            let seq = load sequence[slot_of(pos)];
            if seq == pos + 1 {
                let claimed = cas dequeue_pos: pos => pos + 1;
                if claimed.is_ok() {
                    let value = load@relaxed slot[slot_of(pos)];
                    store sequence[slot_of(pos)] = pos + CAP as u64;
                    result = Some(value);
                    break;
                }
                pos = load dequeue_pos;
            } else if seq < pos + 1 {
                if crossbeam_fix {
                    let tail = load enqueue_pos;
                    if tail == pos { break; }
                    pos = load dequeue_pos;
                } else {
                    break;
                }
            } else {
                pos = load dequeue_pos;
            }
        }
        match result {
            None => {
                aux {
                    assert!(!must_find, "try_dequeue reported empty, but an enqueue that finished before it began is still queued");
                }
            }
            Some(v) => {
                aux {
                    let at = in_queue.iter().position(|&x| x == v);
                    assert!(at.is_some(), "dequeued {v}, which is not in the queue (lost, duplicated or torn)");
                    in_queue.remove(at.unwrap());
                    let from = producer_of(v);
                    assert!(v > last_taken_from[from], "items from producer {from} left out of order");
                    last_taken_from[from] = v;
                    dequeues += 1;
                }
                received += 1;
                checksum = checksum.wrapping_add(v);
            }
        }
    }
    log!("consumer received {received} items, checksum {checksum}");
}

invariant positions_ordered: dequeue_pos <= enqueue_pos && enqueue_pos <= dequeue_pos + CAP as u64;

transition positions_only_advance: old(enqueue_pos) <= enqueue_pos && old(dequeue_pos) <= dequeue_pos;

property consumer_finishes: always eventually consumer[0].done();

expect [] => assertion;
expect [crossbeam_fix] => pass;
expect [crossbeam_fix, publish_first] => assertion;
```

What changed in the program, beyond spelling:
- **The payload accesses are `relaxed`.** In the correct order, the producer's write to a slot is
  followed by its `seqcst` store to `sequence`, and the consumer reads the slot only after a
  `seqcst` load saw that store. The slot's read is therefore ordered after its write by other
  operations, the program is robust, and the checker explores it sequentially with liveness. On
  AArch64 and RISC-V the payload moves with plain loads and stores. With `publish_first` the
  write is no longer ordered before the read, which is the torn read the variant exists to show.
- **The positions and sequence numbers stay `seqcst`.** The file's specification is strict
  linearizability: "empty" may not be reported after an enqueue has returned. A `release` publish
  can sit unseen by the consumer after the producer has moved on, so weakening it would make the
  `crossbeam_fix` expectation fail, correctly. Vyukov's original uses weaker orderings and
  promises less. Stating that weaker promise and checking it is a second file, not this one.
- **`CAP` is a param,** so the arrays are declared with it and initialized by index, and
  `initial_sequence` is gone.
- **`#[align(64)]`** keeps the two positions on separate cache lines. It is layout, set by
  the front end, the same under both backends.
- The failed `cas` still reloads `enqueue_pos`, as v2 did, so the steps are v2's. Using the value
  in `Err` would save a load and is the better program.

The three expectations are v2's verdicts, and the prototype keeps them with the slots `relaxed`:
the robustness test finds no race involving a slot, and `crossbeam_fix` passes with liveness over
110,562 states. v2 explored 34,810; the difference is the happens-before clocks the test keeps in
each state. `received` and `result` carry types for the prototype's inference, as in Paxos.

## The prototype

`dangerc` compiles a `.dg` file into two Rust programs, as v2 did: a native build on OS threads
and `std` atomics, and a model that `danger-rt` explores. The native build is one file that
rustc, the Rattle fork's own backend and its LLVM backend all compile. [PROTOTYPE.md](../PROTOTYPE.md) gives the
lowering. This section says how the prototype differs from the rest of this page.

**Implemented as specified:** every item and statement in [the grammar](#the-grammar) except
those listed below; operations as expressions; the five orderings, emitted exactly as Rust's
`Ordering` in the native build; `param`, `variant` (`danger --variant NAME`) and
`model { constraint .. }`; `aux` and `announce(e)`; typed mailboxes with `reply`, `Pid<M>` and
`Sender`, sends type-checked by `rustc`; the `leak` verdict; `level` with S6's nesting and
blocking rules; `dormant` and `start`; `fair weak` and `fair strong` on a proc set or member;
`eventually always`; `#[align(N)]`.

**The checker's steps** are v2's: a step runs from an interleaving point through the local code,
`aux` code, sends and unlocks that follow it, and `--fine` gives every send and unlock its own
transition. Lipton reduction for the coarse steps is proved in `proofs/src/Reduction.antt`
(`reduction`), with its remaining gaps listed in `proofs/README.md`.

**Checked differently:**
- **Weak orderings.** The checker does not decide robustness in the sense of Lahav and Margalit,
  and has no view exploration. It applies RC11's DRF-SC theorem (Lahav et al., PLDI 2017): if
  every race in every sequentially consistent execution is between two `seqcst` accesses, the
  program has only sequentially consistent behaviors. During exploration it keeps vector clocks
  in the state, canonicalized by rank, with happens-before from program order, `release` writes
  read by `acquire` reads, and unlock-to-lock. Release sequences and fences add nothing, which can
  only report more races. The first failed load of a `load .. until` is a step of its own, since
  on hardware the wait spins and that load can race with the store that ends it. A safety
  violation is reported first. Otherwise a race involving a weaker access is `NOT ROBUST`, the run
  is refused, and both accesses and the trace are printed. Liveness on a passing program prints
  its added assumption: every write eventually becomes visible to every thread.
  - DRF-SC is sufficient for robustness, not necessary. Message passing by a `release` store and
    an `acquire` wait is robust, and the prototype refuses it: the wait's failed loads race with
    the store. `relaxed` data ordered by `seqcst` accesses, as in the MPMC queue, passes.
  - That the prototype's step semantics is an instance of RC11's, which the theorem needs, is
    argued and not proved.
- **`#[model(havoc)]`** takes a location out of the test; its loads return any value ever stored
  there.
- **Linearity.** A message type is linear unless it derives `Copy` or has an `impl Drop` in the
  file. A linear type's arms may not use `_` or `..`, whatever the skipped fields' types. A `leak`
  is reported at a state where no process can move, that is not a deadlock, with a linear message
  queued. A message deferred forever in a cycle is not reported. Every message type must be
  `Clone`, because the model's states are cloned.
- **Contracts** become model-only assertions: `requires` at a handler's entry, `ensures` at its
  exit with `.old` snapshots, a machine law at the start and after every handler, and a loop's
  `invariant` and `measure` on every iteration. `total_if` is parsed and ignored. `#[inductive]` is
  accepted and checked as an ordinary invariant; there is no `--inductive`.
- **`#[total]`** checks that every lock has a level and every `receive` is exhaustive. It does not
  check panics or termination, and neither does S6's ban on non-total calls under a leveled lock.
  S6's ban on `blocking` effects under a leveled lock or a semaphore is checked, through the
  functions a process calls.
  A nested acquisition under leveled locks is still its own step.
- **`race`** is rejected as a verdict: it needs `unsafe` cells, which the prototype lacks.
- **Params and variants are constants per build.** The model is rebuilt for each `model` block
  and each list of variants, where the fork would compile one model for every expectation.

**Limits:**
- An operation's place is a `shared` item, one element of a `shared` array, or a field of either
  when its type is a struct of `Atomic<T>`, `[Atomic<T>; N]` and `Mutex<T>` fields: `load q.head`,
  `store slots[i].seq = v`, `lock g = accounts[i].balance { .. }`. It is not a field behind `&self`.
- A shared struct is laid out as one item per field, named `q_head` in traces, and an array of
  structs as one array per field. Put `#[align(N)]` on the fields. No other code may use the
  struct, a field may not be another struct, and an array of structs may not have an array field.
- A function that contains an operation is inlined into each process that calls it, and its local
  `v` is the process's local `FUNCTION_v` in traces and predicates. A call is refused, by name,
  when the function is recursive, generic, `#[model]` or `#[native]`, or takes or returns a
  reference; when a method contains the operation; and from `aux` code, a predicate or a closure.
  The local explorer checks only the calls that processes make. A Cargo package whose Rust code
  calls such a function needs the MIR explorer.
- An operation on the right of `&&` or `||` runs only when the left side does not decide the
  result. One inside a closure, or inside braces in an expression, is refused, because it might
  not run. The value of `store`, `swap`, `fetch` and `cas` extends as far right as it can:
  `fetch x += 1 == 0` adds `1 == 0`, so write `(fetch x += 1) == 0`.
- A `match`, `if let` or `while let` whose arm contains an interleaving point, or leaves its loop,
  copies the matched value into the model state. The value needs a type the prototype can infer
  (bind it with `let v: T = ..;` otherwise), a guard may not contain an operation, and the pattern
  may not use `mut` or `ref`. A `let` condition joined by `&&` may not guard an interleaving point.
- `break`, `continue`, `return` and `?` inside an expression, as in
  `let v = match o { Some(v) => v, None => continue };`, are refused: write them as statements.
- A name bound by a destructuring `let` may be read after a later interleaving point only if the
  pattern is a tuple and its types are written: `let (a, b): (u64, bool) = both(x);`.
- A local that lives across an interleaving point needs a type when its initializer does not
  show one: an integer literal, `None`, a `match`, or most method calls. A local that shadows an
  outer one appears in traces as `NAME__2`, and a predicate that reads `NAME` reads the outer one.
- A `for` loop containing an interleaving point ranges over `lo..hi`, or over a sequence named by
  a local, `v.iter()`, `&v` or `v`, which is stepped through by index (each `x` reads `v[k]`); it
  binds one name, which its body may not bind again.
- `fair` names proc sets and members; labels, `choose` branches and mailbox actions are not
  actions yet.
- A native panic unwinds the thread, so guards are dropped, where S8 says it aborts.

## Changes made for the proved parser

The fork's parser is proved against its grammar spec and reads one token ahead with no
backtracking, so a few of the forms above change where it could not take them as written. The
fork's parser takes these items (each refused by `resolve` until it is lowered):
- `shared` with `level`, `aux`, `param` and `variant`;
- `invariant` and `transition`;
- `proc`, with its index, `daemon`, `unfair`, `dormant`, `mailbox<M, reply R>(disciplines)`,
  clauses and body;
- `machine`, with `var`, `ghost` laws and `start`/`hot` states holding `entry`, `on .. from .. if`,
  `defer` and `else after`;
- `spec`, with `var`, `action` (`fair`, `fair strong`, bindings and `when`), `invariant` and
  `property`, and `monitor .. observes`;
- `property` in its four temporal forms, with `for i in range`;
- `fair weak` and `fair strong` on an action path;
- `refines`, `model` and `expect`.

It also takes these statements, which `typeck` refuses, because `resolve` does not read
expressions:
- the atomics `load`, `store`, `swap`, `fetch`, `cas`, `cas_weak` and `fence`, with their
  orderings, as expressions;
- `send to`, `goto`, `label`, `start` and `aux let`, as expressions;
- `lock .. until`, `choose`, `aux { }` and `receive` (arms with `from` and `if`, `defer` and
  `else after`), as blocks that need no `;`.

The changes, and why:
- **`proc` and `machine` modifiers come in a fixed order:** the words `daemon`, `unfair` and
  `dormant` in any order, then `mailbox`. The tree gives each part of an item one fixed slot, and
  the words are one list, so a `mailbox` between two words would need a second list.
- **`shared NAME: T level E = V;`** reads `E` as an expression without assignment, so the `=` ends
  it.
- **`aux` and `param` parse without `= INIT`,** because they share the production of `static`.
  The pass that lowers them must refuse a missing initializer.
- **A temporal formula that starts with `eventually` or `always` always takes it as the temporal
  word,** so the formula cannot start with a variable of either name. `always` must be followed by
  `eventually`, as in the grammar.
- **`fair` is recognized by `fair` then any identifier,** where the table above asks for `weak` or
  `strong`. The item then requires one of the two. `fair x` is not valid Rattle, so nothing else
  changes meaning.
- **`model` and `expect` are items only at the top level, not inside a block.** In a block,
  `model { .. }` is a struct literal and `expect[i]` an index, both valid Rattle. The table above
  says `model` is safe anywhere, which is wrong.
- **`expect` is recognized by `expect [`,** as in the grammar. The table's "then an identifier"
  does not match it.
- **A `model` block lists its assignments before its constraints.** Each list in the tree holds one
  kind of node, and `NAME = EXPR;` and `constraint EXPR;` differ. `constraint = 3;` is an
  assignment to a `param` named `constraint`.
- **`store`, `swap` and `fetch` read `PLACE = EXPR` or `PLACE op= EXPR` as one assignment
  expression,** which the pass that lowers them checks for a place on the left, `=` for `store` and
  `swap`, and one of the five operators for `fetch`. The parser would otherwise need a step that
  decides on the operator after reading the place, and the assignment grammar already reads all
  six.
- **A place is any operand without binary operators** (`*p`, `a.b[i]`, a call), and an ordering
  any identifier. The lowering pass refuses what is not a place or one of the five orderings.
- **`load PLACE until |v| COND` reads `|v| COND` as a closure,** which it is in Rattle's grammar.
- **`fence` is recognized by `fence ;` in every file,** where the table above says `.dg` only. The
  parser does not know which kind of file it reads. A statement that is only a variable named
  `fence` changes meaning, and does nothing either way.
- **A machine's `entry`, handler and timeout bodies are kept as text,** as a function's body is,
  and read with the block grammar when a pass asks for them. `goto` is a statement of that grammar.
- **`send` is recognized by `send` then any identifier,** where the table above asks for the word
  `to`. The statement then requires `to`. `send x` is not valid Rattle.
- **`receive`, `choose` and `aux {` are recognized in every file,** where the table above says
  `.dg` only, for the reason `fence` is. A struct literal of a type with one of those names must
  be written with a path, as in `self::choose { .. }`.
- **A `lock`'s place is any operand without binary operators,** as an atomic's is.
- **`choose`'s branches are read as a `match`'s arms,** so the parser also takes a guard, a
  pattern that is not a name, a body that is not a block, and commas. Lowering must refuse
  them. The arm grammar exists and is proved; a second list of `NAME => BLOCK` would need its own.
- **A `receive` takes its `else` among its arms, not only last,** and an arm that starts with the
  word `defer` is a `defer`. Lowering must refuse an `else` that is not last, or a second one.

## Risks and open questions

Ranked by what they would cost in three years.

1. **`relaxed` without load buffering holds only because each backend lowers it with care.** On
   AArch64 the proof in `proofs/src/LoadBuffering.antt` shows that LLVM's own `monotonic` allows
   load buffering, so relaxed loads become acquire loads there. Every new weakly ordered target
   needs the same proof, and its litmus test on hardware, before it is supported.
   - **What the proofs cover:** `proofs/src/AcquireOrder.antt` (`acquire_loads_forbid_every_reads_from_cycle`) proves the general claim: in any ARMv8-consistent execution where every load is an acquire, program order plus reads-from is acyclic. `LoadBuffering.antt` is the concrete litmus test.
2. **Proving a model-checked invariant for all sizes is research, not engineering.**
   `#[inductive]` needs a verification-condition generator for steps over Rattle's thread machine,
   a translation of executable predicates into AnTT, and proofs that hold under the memory model.
   Rattle's logic has lock invariants and user-defined ghost algebras, which is the right
   foundation, but nothing in the fork shows the bridge is tractable. If it is not, Danger's
   global properties stay bounded, and the "beyond the bounds" table keeps only its first five
   rows.
3. **Extending MIR's trusted semantics forks the one thing the plan said not to fork.** MIR⁺ adds
   `relaxed` to `History.antt` and its proofs. The backends stay byte-identical, but the logic
   does not, and every upstream change to the machine semantics becomes a merge by hand. The
   alternative, carrying orderings as metadata beside unchanged MIR, would mean proofs and LLVM
   binaries talk about different programs, which is worse.
4. **The LLVM path has no theorem and the widest surface.** Layout, aborts, floats, tables and
   atomics must each match by construction and by test. The differential suite is the only
   defense, and it needs AArch64 and RISC-V hardware in CI, plus a port of the runtime and the
   `os` layer to each target before a single test can run there.
5. **`noalias` rests on `unsafe` code obeying Rust's aliasing rules.** Release speed comes first
   ([CONTRIBUTING.md](../CONTRIBUTING.md#rules-for-every-change)), so the LLVM path emits `noalias` as rustc does, and an `unsafe`
   block that breaks Tree Borrows miscompiles there as it would under rustc. Neither MIR's
   semantics nor the checker detects such a break. Closing that takes an aliasing model in MIR.
6. **`send` and `receive` only inside a `proc` or `machine`.** A protocol helper that sends cannot
   be a function. `macro_rules!` covers small cases. The real fix is a typed capability, such as
   `&Inbox<M>`, that a function can take, and I did not design it.
7. **Unbounded mailboxes.** A native mailbox with no back-pressure is a memory leak under load. A
   bounded mailbox makes `send` block, which makes `send` an interleaving point whose kind depends
   on its target's type. That needs `Pid` to carry the bound, and is reserved.
8. **Static process sets.** `dormant` and `start` cover a fixed pool. Threads from
   `thread::scope` are explored but cannot be named in a property. A server that spawns per
   connection has no good expression yet.
9. **Levels for arrays of locks.** One constant level per `shared` item cannot order two locks of
   one array. `ascending` (S6) orders them by index, with evidence the compiler reads from the
   source. An order that is not by index (by a key the elements hold) still has no syntax.
10. **Linear messages and leaks are checked, not proved.** A `leak` verdict is bounded like any
    other. A static rule strong enough to prove a mailbox drains would reject the examples.
11. **Positional anchoring across function calls.** An `aux` block at the top of a function
    belongs to an operation in its caller. That is well defined and easy to misread. A lint for
    `aux` code that precedes every operation in its function would help.
12. **The dev loop covers x86-64 Linux and AArch64 (Linux and macOS).** On other targets (such as
    RISC-V), dev builds fall back to LLVM `-O0`.
13. **Checked operators cost speed until proved.** Rust's release builds do not pay for overflow
    checks. Danger's do, by principle 3. Benchmarks against Rust must be read with that in mind,
    and the answer to a hot loop is a proof or `wrapping_add`, not a flag.
14. **Dialect-only words.** `receive {`, `choose {`, `aux {` and `fence;` are recognized only in
    `.dg` files. That makes the parser's behavior depend on a file's dialect in a new way, and the
    parser proofs must cover both modes.
15. **Debug info on the LLVM path** depends on MIR keeping source spans, which I did not verify.

**Not resolved:**
- Whether Rattle's logic can host step-level invariants (risk 2).
- How a function sends or receives (risk 6).
- Whether `shared x: u64` should keep meaning an atomic implicitly, or be written
  `Atomic<u64>`. v3 keeps the sugar because the examples read better; the explicit form is the one
  a struct field must use, so there are two spellings of one type.
- Whether the default ordering should be `seqcst`. It is the safe default and the slow one. A
  crate-level attribute requiring every access to state its ordering may be the better rule for
  library code.
- The native meaning of `choose`. v2 leaves it to an environment source; v3 does not improve on
  that.
