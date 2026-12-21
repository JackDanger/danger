# Rattle's logic

Each library's `src/Lib.antt` lists its modules in reading order.

| Library | What it holds |
|---|---|
| [`semantics`](semantics/README.md) | What a MIR program does |
| [`guarantees`](guarantees/README.md) | What is proved of a whole program |
| `assertions`, `triples`, `ownership`, `specs`, `descriptions`, `generated` | The [definitions](#what-to-read) that a crate's theorem is stated in |
| `sep` | The rules of the separation logic, and its adequacy |
| `types` | The rules for lifetimes, borrows and ownership |
| `contracts` | The rules for calls and witnesses, and linking |
| [`statements`](statements/README.md) | Goals, and the theorems that join their proofs |
| `glue` | What else the compiler's terms cite |
| [`typing`](typing/README.md) | The rules that prove safe code |
| [`coroutines`](coroutines/README.md), [`futures`](futures/README.md) | Proving a body that yields as straight-line code |
| [`checker`](checker/README.md) | Checking a generated derivation |
| [`reordering`](reordering/README.md) | A claim also holds with each `close` counted at its request |
| `floats` | A float's value in AnTT's reals, rounding, and bounds on rounding errors |
| [`assembly`](assembly/README.md) | Writing an `asm fn`'s code, and proving it |
| [`routines`](routines/README.md), `swapping` | A program's theorem with an `asm fn`'s code in it |
| [`foreign`](foreign/README.md) | A program's theorem, given its foreign functions' contracts |
| `linux` | Linux's system calls, and the host that programs link with |

All of the logic beyond the choice tree, its folds and the form of a spec may still change.

## Big ideas

- **A function means a tree, and its contract is a spec, which is any predicate on its run.** A run is the tree with its calls left open, and the ownership that its signature gives. `requires` and `ensures` are sugar for `partial`, and each triple read off a spec is a row that callers may pick. What a thread owes and its shares of the right to start endless threads are one value, its account. `partial` and `total` leave it alone. A function that returns or takes a guard or a handle writes a triple whose conditions also bind the account, before and after the call. A crate can export only rows that its specs imply. Generic code is proved once for `partial` and `total` alike.
- **The logic knows no system call by name, but for a panic's `report`.** It keeps a log of requests and replies, and one rule extends it by the caller's own ghost step for each. Most contracts and claims read only its completed calls, through `calls_of`. Reading, writing, errors and descriptors are defined by libraries. A crate states the calls that it makes, and the link checks them against the host's table.
- **The log is shared out among sessions.** An invariant owns it. The `io` clauses own session 0 and the right to start others, and a value such as a `File` owns one of those, which it may end for good. An `always io` holds of the log after each call of its function, and of the sessions that the function starts.
- **Exiting and IO with no spec are permissions in a signature.** A function in source has them only if it is `#[unconfined]`. Detaching a thread is a third, which only a handwritten contract asks for. Whoever makes a witness shows them, so generic code and `dyn` never mention them.
- **A triple can say which operations its code may perform.** Panics, running out of heap, spawns, system calls, mapping, remapping and unmapping pages, waits and wakes each need the triple's permission, and a callee or a new thread does only what its caller may. By default a triple permits them all.
- **Assertions depend on what a thread has seen.** So memory changes hands only through a release and an acquire, even at the end of a lifetime.
- **Borrows and invariants store formulas, and formulas name types and specs.** So a type can recur through a lock or a `dyn`, with no step index.
- **Each thread reads a formula as its own.** Only a type's definition says "this thread", as `Cell`'s sharing does. An impl of `Send` or `Sync` owes that every thread reads the definition alike, and a spawn passes only such formulas.
- **A `&mut` has a ghost name that tracks its value.** Its lender learns the last value, with no prophecy.
- **Sharing is delayed.** A shared place stays a full borrow until someone looks into it, so no spec has to pass a type's laws. At any type, `shared_place` shows that it is aligned.
- **A proof sees its callees' contracts and never their bodies.** One theorem links the crates. Termination needs a measure that falls at each call.
- **A promise binds whoever makes it.** A thread that owes a wake-up, such as for a lock that it holds, can't loop, recur, wait or hang freely, even in partial code. So on a fair run with finitely many setbacks a total call returns unless the program ends, whatever `main` and the other threads claim.
- **Any code may start a thread that never ends, but `main` has to account for it.** A spawn leaves a share of `running` in the child's name, and the child gets it out only by binding itself to end. `main` hands in the whole when it returns, or at its start if it is a total `main` in source. So on such a run every thread returns once `main` has, unless the program may detach.
- **A crate is proved for every valid target.** It states anything more that it needs, such as aligned atomics or a platform's system calls. `core` needs 64 bits, so today every program that uses it does.
- **The logic is generic in a universe level.** Clauses, ghost parameters and the predicates in a type's name are at that level or lifted to it, and all crates link at one level. An item with further levels is proved once for all of them. No term ranges over levels, so the link adds it at each list of levels that the program uses (`statements/src/Linking/Instances.antt`).

## What to read

**A program's theorem** is in [`guarantees`](guarantees/README.md). Its README lists what it trusts, which includes parts of `generated`, but not the triple. It covers only `main`'s contract.

**A crate's theorem** covers every other contract, and is stated in the logic. Nearly all of its meaning comes from these libraries. In reading order:

| Library | What it defines |
|---|---|
| `assertions` | Assertions and ghost state |
| `triples` | The triple, and the machine's state as an assertion |
| `ownership` | Lifetimes, borrows, what a type owns, and how a clause reads a value |
| `specs` | Specs, calls, bounds and markers |
| `linux/signatures`, `linux/inputs` | How a crate describes each system call, and what Linux gives a program at launch |
| `descriptions` | What the compiler's description of a function, a type or a crate means |
| `generated` | What a header in source means |

A few of their definitions are built from a proof. Most such lemmas are in those libraries' `Proofs/`, which a reader can skip; `specs`' has the first rules of the separation logic, and in `SepScript` the proof mode's steps, such as `have` and `update`. `triples` also cites `NoneBelow` and `All`, from the semantics' `Proofs/`. `//logic/generated:trusted_test` lists the files that do either, and fails on any other.

The theorem also depends on:

- Whatever else its specs cite, or those of a crate below it. The library's stay within these, but for `core`'s bounds on rounding errors, which cite `floats`' `Value` and `Rounds` and so trust what those import. `core`'s `Element` also cites `coded_by_model`, in `types/src/Rules/Algebras.antt`.
- What its statics' descriptions cite, such as `sep`'s `repeated` in `heap`'s. The crate's proof checks each description's type and first value against the static's MIR.
- The `pub from` lines of `glue`, through which the compiler names many of these definitions.
- The data in a few records of `glue` that also hold long proofs, and what that cites there: `proved_copy`, `tuple_copies`, `tuple_uses` and `rule_by_fields`.
- For a library, the check that its MIR is well typed: `TypedCrate`, in `statements/src/Linking/Headers.antt`, and what that cites. A program's verdict doesn't trust it.
- [`assembly`](assembly/README.md), and `swapping`'s `stub_uses`, for an `asm fn`.
- Each `impl Owns` that it mentions. No law constrains how one decodes a value.
- The descriptions and readers that the compiler writes for it.

The theorem names only the contracts that the crate exports. Any other is stated by its function's goal, `GoalOf` in `generated/src/Linking.antt`, and by what `ranked` in `glue/src/Linking.antt` makes of the goal's proof.

The compiler refuses any other text of the logic, so editing it rebuilds the compiler. The exceptions are `checker`, `reordering`, `linux/descriptors`, `linux/host` and AnTT's `text`, which a build may replace, along with what a spec cites from them. `//bazel:stated_logic` has the list.

Adequacy ties the triple to the machine through `main`, and through each call whose every row gives a total row's precondition (`contracts/src/Returning.antt`), or that of a row within a limit (`contracts/src/Limits.antt`).

**Twelve tests of the hard parts** conclude the same `IsCorrect`, in `contracts/tests/src/HardParts.antt`. They run on a toy Linux and have no headers, so they aren't `IsVerified`. The server has a partial `main` and the allocator's test leaves an endless thread behind, so that their total calls return is a second theorem, `AlwaysReturns`.

**The other tests in `contracts`** stop at the lemma before it, `IsAdequate` in `contracts/src/Main.antt`. To believe one, read that, `contracts/src/{Program,Crate}.antt`, `sep/src/Conclusion.antt`, `specs/src/{Spec,Forms/Header,Termination}.antt`, `triples/src/{Outside,Fold}.antt` and `semantics`. Read the claim's `Outside` too, since nothing checks which calls it assumes to return. It also uses `sep`'s `Cost.raised` and `triples`' `Memory.{Protocol,Permissions}`. Its fields `specs` and `marked` alone are stated in the logic, so they mean only what the triple does. If the executable lists `rules`, those decide which types are `Send` and `Sync` in its specs; otherwise the specs hold whichever are.

AnTT checks the rest, with no axiom and with its native numbers and strings. For the design, read `specs/src/Spec.antt` and `Forms/Header.antt`, `ownership/src/{Formula,Meaning,Stored/World}.antt`, then `triples/src/{Rule,Triple}.antt` and `specs/src/Contract.antt` with `Forms/Picking.antt`.

## Tests

These are under `contracts/tests/src`, in handwritten MIR. Most come with a broken twin, which runs on x86-64. A closed theorem holds on every valid target that has what it needs, or else on three: 32 and 64 bits little-endian, and 64 bits big-endian.

| Part | Folder |
|---|---|
| Guarantees without effect rows | `Termination`, `Effects` |
| Linking crates | `Basics`, `Termination`, `Types/{Vec,Weakening}` |
| Types and contracts by name | `Queue`, `Types/Lender`, `Termination/StoredDrops` |
| Witnesses | `Types/{Traits,Vec,Opened,Constants,Markers}` |
| Specs with several triples and other predicates | `Specs` |
| What a lender gets back | `Types/Lender`, `Queue` |
| `Send` and `Sync` | `Types/SendAndSync`, `Memory/Cells` |
| Borrows under weak memory | `Threads/Sync` |
| Deadlock and waiting | `Threads/{Levels,Waiting,Condvar,Channel,Fifo,Servers}` |
| Joining and detaching | `Threads/Joining`, `Together` |
| Ownership and algebras that an author defines | `Types/{OwnedEnum,Algebras}` |
| Floats and `MaybeNan` | `Floats`, `Numbers` |
| Vectors and wide arithmetic | `Basics/Vectors`, `Numbers` |
| Addresses and niches | `Memory/Addresses`, `Types/{SafeCode,Reprs,Chars}` |
| Statics, the allocator and cells | `Memory/{Heap,Fair,Cells,ReadOnly,Stages}` |
| IO and foreign code | `Io` |
| Async and coroutines | `Async` |
| `impl Trait` | `Types/ImplTrait`, `Async/Woken` |
| Typing rules for safe code | `Types/{SafeCode,Indirect}` |
| Several parts in one program | `Queue`, `Together` |
| A contract in a higher universe | `../../universes`. `tests/programs/levels` is the compiled case |

## Limits

Some of these limit only the handwritten tests in `contracts`. [`guarantees`](guarantees/README.md#limits) lists those of a program's theorem.

### What would need a redesign

Each of these is argued, not tried.

- **Contracts about IO.** The `io` clauses are a placeholder for a design that is still to come. Only one thread at a time can use them, though it can hand sessions to others. Outside `main` they say nothing of a session that the function is handed, and a claim about one session says nothing of the rest. The link's claims say which requests may occur, but order only the completed calls, so none is about a pipe yet.
- **A total channel with several senders or receivers, or one that a server feeds.** A futex has one level at a time and an obligation can't change threads.
- **A total row from `terminates` and a partial one.** That changes the call rule.

### What `IsCorrect` doesn't say

- Every contract allows running out of stack, and unless it says otherwise, of heap. So a body that only aborts for lack of heap meets any such contract.
- Every contract also allows `table_overflow`, since tables are built at run time. The tree shows where room is reserved, but no triple can say that there is enough.
- And it allows `type_overflow`, which is how generic code gets its layouts. So a function that names a type which is too large for the target, or nested by value or reached through associated types beyond the build's `max_type_depth`, meets any contract. So does one whose infinite type, invalid vector type or circular witness shows only inside a generic callee, and a generic function that a foreign tree calls at the wrong kinds. No theorem says that those are the only causes left.
- A link checks no types or kinds, so the compiler's verdict also needs `ProgramIsTyped`. The tests in `contracts` don't type check their MIR, and show a run instead.
- It doesn't rule out going past the end of a heap allocation, using a freed `Box` or freeing one twice, since those needn't fault on the machine. Only the logic refuses them. It goes by who owns the bytes, so a raw pointer to a freed block may be used again by whoever gets those bytes next. Nothing rules out a leak.
- A host that calls in is covered only as a foreign tree on our machine, which is assumed to have a triple (`Io/Host`).
- It doesn't say that ids are unique. The link refuses a clash between crates, but not within one.
- It is about MIR. Carrying it to a binary is the backend's theorem.

### Termination and deadlock

- Termination is always of fair runs: each thread gets its turns, and each write becomes visible. A claim lists the calls that it assumes to return, and any other may hang. It also assumes that the answers which it counts as setbacks are finitely many in the whole run. That last is too strong for a server that retries, which would need a count for each thread. The compiler's claims assume neither. A fair run is shown to exist only if no tree has an `await_reply` of its own, which is true of MIR's by reading, and only on a platform that can answer quietly.
- A program that reads to the end of a file terminates only if it assumes that input to be finite. That is assumed of its reads, so a loop that rewinds the file passes too.
- Under those assumptions a total call can't stay unreturned unless the program ends. The machine doesn't see which row a caller picked, so the theorem asks that every row of the function gives a total row's precondition. One declared row with a weaker precondition voids it, generic code has it only at total witnesses, and `statements` doesn't state it yet. By reading, `Mutex::lock` doesn't have it, since it has rows for a mutex with no level; a caller that requires a level can.
- A thread may exit or abort while it owes a wake-up, and total code may sleep until then.
- A server is a partial loop round total calls. Nothing says that it has answered its input, that its workers lose no wake-up, or that its partial code never deadlocks.
- A program that may detach doesn't claim that its other threads return, even those that it joins. One that may not can still leave threads running when `main` returns, if each is bound to end, and they can start more such threads without end. An exit or an abort needs no share.
- A retired thread owes a farewell until it ends. That has a level like any debt, so the thread waits only below it and calls only code with a measure. A child can retire at its start for no share, which is how total code starts a total child. It then has no share of its own for a partial child.
- Total code waits only for a promise, and a child that owes one runs no partial loop or call. So a total `main` can't stop a server and wait for it, which is argued and not tested.
- A thread that owes nothing has a share, so partial code has one when it is entered. Total code that starts a partial child has to ask for one in its precondition. In source, only a program with a partial `main` has shares.
- Only equal shares add up, so a share that comes back out of order is a spare one in the account until its twin comes. A handle's model names its share. A type that hides the model, such as a `dyn`, loses the share unless its contract names it, and so does a leaked handle.
- That a static can hold a handle or a share like any other value, until `main` takes it back, is argued and not tried.
- That the other threads return under a partial `main` that can't detach is in `Keeps`, but not in `IsCorrect`.
- A waiter may keep waiting only for a promise that it names, or for one that was paid for with a credit, a numbered ghost token, below a fixed bound. So a futex lock or a compare-exchange loop is total only with a credit for each rival's turn, drawn before the lock's bound is fixed. A lock that is taken without such a bound has to hand itself to a waiter in the end, as `core`'s does.
- While a promise is owed, only code with a measure is called. That is total code, or a function whose triple binds the account, which may run for good once it has paid. So there is no partial callback or drop, `dyn` with the default contract, plain `Mutex`, plain `join` or system call that may hang. A new thread may start in debt, but only by a total row or by one written by hand with no measure, whose own partial calls wait until it owes nothing.
- A thread can hand a promise to a child at the spawn (`Threads/Handing`). That costs a credit and renames the promise, so the spawner has to know what holds it: it can't be hidden in a closure. So `std`'s `Promise::spawn` passes it as the closure's argument.
- A promise is kept only by waking every sleeper at its address. No timeout is bounded, so a timed wait hides a lost wake-up.
- The machine's futex may return spuriously, even endlessly, so the total `Condvar`'s `wait` loops until it is notified. It has only `notify_all`, and two sets of contracts: any waiters with every notification promised in advance, or one waiter with only the next one promised. A smaller program shows that a `wait` which passes spurious returns on can starve the notifier.
- The channel's theorem says that the program ends: every fair run receives all n items in order, or runs out of memory. That holds for any `u64` n and any capacity from 1 to 2^32 - 2, or under 2^29 at 32 bits. `main` can return before the producer does.
- That channel has one sender and one receiver, each fixed to its thread, and is never freed. Its credits are drawn first, so the number of items is bounded before it is made. Its levels rise with each item, so a thread that owes anything else needs a bound on the items. It can't run under `join`, which may call both closures on one thread.
- Lock levels are numbers, so lock coupling has none. Partial code has to take leveled locks in order too. Total code can't lock a `Mutex` with no level. A triple that pays a debt doesn't meet a plain `T: Drop` bound. So the `drop` of std's guard, which can go anywhere, has two, and pays only when it is called directly. If a guard leaks, its promise can be forsaken: it is then owed for ever, and any sleeper at its level may count on it.

### Crates and contracts

- Each crate hides its bodies by hand. `Box`, the task queue and the coroutines do, though some tests still open a box. `Box<dyn>` shows its helpers and call depth. A coroutine's layout is part of its interface, and its states are not. A total function shows its lock level.
- Beyond exports, a crate's theorem may list requirements on the target, the program's statics, its system calls and which of them may hang. It may also rely on any fact about the program, even its own predicates. The link shows all these by hand, so a crate's theorem says little until they have been read.
- Where the program may exit or do IO, only a triple's limit rules that out, since a static's type (`Basics/Quits`) or a witness can hold the permission. A foreign function's limit is assumed with its row.
- A limit sees an operation's operands, so it names a descriptor by its number, and says nothing of replies, counts or order. Only the operations in `Allows` can be banned, so atomics, reserving room, and overflowing a stack, a table or a type can't be.
- `await_reply` can't be banned, so a foreign tree that forged a reply would get round a ban on system calls. `semantics/README.md` assumes that none does.
- A call is shown to keep to a limit until it returns, with the threads that it starts, and only if every declared row gives one within the limit at those arguments. Otherwise the theorem is read off a caller (`Effects/Allocating`). A thread that was already running isn't limited, so the call could get it to do a banned operation, and a new thread isn't limited after the return. A spec in source states the limit as its triple's first argument, but `statements` doesn't state that theorem. `generated/tests/src/Limits` has it for a whole program.
- Generic code has a row for every bound on its witnesses, so each has to give the row with the tight bound. That is shown, for a limit and for returning, only at a closure with no captures (`Effects/Generic`, `Termination/GenericCall`). With captures it isn't tried: the other rows may own the closure under another type's name.
- A function with no rows, even one that doesn't exist, meets `StaysWithin` and `AlwaysReturns` in a proved program, since no proof can call it. So a test also shows that its call occurs.
- A limit on `main` reaches `IsVerified` for system calls, panics and the heap's abort (`guarantees/src/Limit.antt`). Its bans on mapping, spawns and futexes are only in the crate's theorem. The executable's statement repeats it for system calls and panics.
- A limited caller can't use a row whose fold is fixed and unlimited, such as the default drop's or the queue allocator's. So banning even one operation, other than a panic, bars every such callee, and all compiled code with plain clauses. A `dyn`'s limit is fixed when it is erased. Nothing relates the bare `performs_only` to the triple.
- `partial` and `total` each say which operations they may perform, and `total` takes a measure. A lock level is a precondition, and so is owing nothing for `partial`, though stored rows and bounds still carry a level. `Specs/Misfits` has the two things that `partial` and `total` can't say.
- `terminates` and a partial triple give a total one only on a closed tree that never waits or makes a call that may hang. `Specs/Totality` has the cases.
- A closed tree, `solution`, lacks the machine's aborts for stack and tables.
- Only a total row is shown to hold of its function's closed tree (`sep/src/Proofs/Closing.antt`). A partial one would need a triple that steps past a call made while its thread owes nothing, and only adequacy has those (`triples/src/Leading.antt`).
- Only `Specs` and 11 of the queue's 23 functions have a signature apart from their clauses. The rest go through `one_triple_each`, whose specs put a whole precondition in `run.entry`. A row holds formulas, not arbitrary assertions.
- A caller may still derive a row from an exported one, by showing its bounds or permissions or by a proved weakening. Foreign functions are proved to meet their rows, not their whole specs.
- A `dyn` or a function pointer that stores a spec leaves out the triples that bind the account.
- A conjunct that is neither a row nor a fact about the tree is proved and is in `IsAdequate`, but no caller can use it.
- A triple's proof can use a callee's other predicates as facts about the program, but learns nothing of its own call from them. No contract from source exports one. Only `main`'s reach the machine's runs, and they have no rule for loops. They let a fault pass and a load give any answer, so they say nothing through memory. "Terminates" also holds of a system call that hangs.
- `Copy` and `Any` are joined beside the link, so exports that mention them take the table as a parameter.
- A `Sync` type is `Send` too, since a shared place stays a full borrow until someone looks into it. So only the type checker keeps a lock's guard on its thread, and a `Sync` wrapper that owns an `Rc` has no proof. Both markers go by a definition's form, so one that mentions its thread harmlessly has neither.
- `T: Unpin` says that no definition gives `T` a pinned state, so an impl of it has no law. A struct or an enum has such a state when a `pin` field does, so that enum gets a tag of its own. Tuples and arrays have none. An `impl Owns` can give one only to a type with a `pin` field.
- An awaited future lies in its parent's frame (`Async/Library/Double`), so editing it can change the parent's layout. The compiler puts generic variables there too. `Async/Library/Then` is lowered by hand with its variables on the heap, so its proof sees each allocation. Its total constructor, poll and drop then need the allocator's lock level.
- A closure with no clauses can't have its tree's weakest precondition as its contract, since a row holds only formulas. Its enclosing function's proof picks a private row instead (`Types/Traits/Inferred`), which the compiler [infers](../compiler/proving/derivation/README.md#a-closures-inferred-contract).
- One proof of a client links with any type behind an `impl Trait`, if that type and each of its impls is a single MIR term.
- No contract says that a future ever becomes ready. A total one only returns from each poll and drop, so a total executor would need a new contract for `poll`.
- All wakers share one bound, so one that forwards makes every poll that uses a waker partial.

### Types and the machine

- There is no weakest precondition, since a triple is a derivation. So a triple can't appear inside an assertion.
- Shares split only in halves.
- A type can own a wand or a `for all` only through a borrow or an invariant. Written directly, it is false.
- A loan can escape on just one branch only in a covariant position of a type that is named `elastic`. References, slices, structs, enums, `Box` and `Rc` are. Arrays, guards, coroutines, function pointers and a `dyn` aren't yet.
- A borrow's way back can update ghost state, but can't make new names or open an invariant.
- A spec's ghost parameters are at the logic's level, so none can hold a name or a predicate at that level, only at a lower one. An author's algebra and values are in `Type 0`.
- A local with no layout aborts on entry, even on a branch that never runs. So compiled code must lay out its value locals on entry and count depth. Only `with_storage` is lazy.
- The tree doesn't show the cache of tables. Claims of progress carry over to a binary only if the cache takes no lock and doesn't use the program's allocator.
- `TypeId`s can be compared, but a proof knows nothing of their hash or order. Source can prove a downcast only at the types that `descriptions/src/Generics/Any.antt` names, and learns nothing of the value.
- A raw pointer's model has its address and block, so generic code forgets which function or table one names.
- A static may point to the start of another, by a proof at the link. None is shown to load with an offset into one.
- A callee says which stages of thread locals it needs alive, and a thread gives up the ghost keys of a stage and all higher ones when it begins a destructor of that stage (`contracts/src/Threads/Winding.antt`). So a destructor can't use a thread local of its own stage. A thread also records the highest level of lock that its destructors may take, since it may still owe a wake-up then.
- No contract can state a thread local's contents, beyond its type's invariant, since a new thread gets no token for one. So test 9's count isn't in its claim.
- A type with a range of valid values has its own steps and place laws, if its `repr` says nothing else. It is owned and shared whole, so there is no `&` or `&mut` to its integer.
- An atomic step opens one atomic invariant.
- A `fetch` that the target lacks is a compare-exchange loop, which has a safety rule and no liveness rule. So only partial code that owes nothing can use one on such a target, while adding and subtracting are one step everywhere. The loop's rule covers only acquire and release, and is tested only at `u32` with one thread.
- A target may lack mapping, threads, thread locals or system calls, and each rule asks only for the one that it uses. A compiled function assumes only those that its own MIR uses, but most tests that need one require all four.
- An atomic has to be aligned to its size, which no type ensures. So a crate with atomics requires a target that aligns a `u32`, or a pointer, that way.
- Every compiled function requires a page size that is a multiple of 4,096, even if it maps nothing.
- No theorem says that `SeqCst` accesses are sequentially consistent, or that x86's usual mapping stays within the machine. Both are only tested on small programs. By such tests they are at least as strong as RC11's, but weaker than C++20's text when mixed with release stores.
- The global view orders some accesses that would otherwise race, such as `SeqCst` updates of different sizes. So a backend can't drop an unused `SeqCst` access, or assume that C++'s mappings hold on other processors.
- `linux/calls` is the table of system calls that the backend's theorem shares. `linux/signatures` repeats it for crates, and the link checks that copy. `linux/generate.sh` writes the copies. The rows come from `linux/table`, which the build takes from the model of x86-64 and Linux. `linux/host/src/Host.antt` is trusted.
- `linux/inputs` has the three statics that hold a program's arguments and environment. It is trusted. The link takes any loader, and `linux/host/src/Loading.antt` shows what it needs of this one.
- `linux/descriptors` says which numbers the kernel may give as descriptors. No verdict assumes that, and the compiler's theorem proves it. With it and `reordering`, which lists its limits, a claim says which file each call reached.
- Most tests' platform is a toy Linux. It is trusted, and isn't checked against Linux. `Io/Connections` needs it to give new descriptors from 3 up, which Linux's `open` doesn't if standard input is closed.
- A claim sees only the calls that the program makes, and not what they do outside it:
  - An answer that counts as a setback is assumed to come finitely often, so if `poll`'s does, a loop on it with a timeout of 0 is proved to end.
  - A call that isn't said to hang is assumed to return, which a read of a fresh `eventfd` doesn't.
  - `/dev/stdout` bypasses a claim about file 1, and `/proc/self/mem` can write memory.
- Plain clauses about IO (`Io/Cat`) cover one thread at a time, and claim no termination. A function that has them can call only functions that don't ask for the default permissions. That test passes a slice as its two parts. A call's signature has only numbers, paths, and buffers that have a fixed size or one beside them. Only one that is sized in bytes by a `usize` may be empty, and its address then has to be 1. A nested pointer needs its own kind of signature, such as `takes_buffers`. Only its first input can be counted. Errors are Linux's, from -1 to -4095, and only `returns_word` allows another negative answer.
- A bound says which static holds each constant, so exports that mention one take the program's list of statics as a parameter. Reading a constant needs its type to be `Copy`.
- A `&` into read-only memory needs `Freezes`, which scalars, structs, enums and arrays have. A constant can also be a reference, a slice or a struct that holds a reference.
- A coroutine can't resume inside a `with_witness`. An unaligned place can only be loaded and stored. A failed downcast doesn't show that the types differ.
- MIR has no generic statics, and no static holds a C function pointer. Lowering may merge constants, but a linker can't.

### Tests

- That a float operation gives no NaN is proved by hand, from the few IEEE laws in `RattleSep.Proofs.Ieee`.
- A vector's lane as a place has no step. Code with a `usize` constant of 2^32 or more, or an `isize` one that is negative or at least 2^31, is proved for one pointer size at a time.
- Vectors have steps for lane-wise operations, `select`, reading a lane, and masked or scattered loads and stores. Other pure operations are proved by running their definitions, so only at a known count. A `scatter`'s active lanes need distinct addresses.
- The tests' allocator aligns to 64, so boxing a vector that needs more aborts as if memory had run out.
- Most proofs are by hand. `typing` supersedes the rules in `contracts/src/Safe`, which some tests still use. Those end lifetimes only in stack order and copy only scalars through a `&`. An `if` on an unknown condition, arrays, `&mut **r`, `yield`, `&mut dyn` and a `Box<dyn>` of any trait but `FnOnce` have no rule, and no rule is used with a thread, cell or IO. The queue's promise needs a ghost protocol, though its code is safe.
- The queue, `Rc`, `Arc`, foreign code and every async program outside `Async/Local` are proved only for safety and results. Those end because they poll a bounded number of times, with a waker that does nothing. The linear future is proved and linked, but nothing runs it. The executor has one task, and canceling reveals only borrows' final values.
- `Types/Vec`'s vector stops growing at 2^29 bytes or elements, and its `push` is specified on a place, not a `&mut`. The typing rules' test still has two slots instead. The generator describes its slice by hand, and not with `RefSlice`. The tests' `Rc<dyn>` can be called, but not shared, cloned or dropped.
