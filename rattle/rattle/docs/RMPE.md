# RMPE: a program that its users can change

**Status: a design. Nothing of the format or the runner is built, and work on it starts after [M7](../tools/arm64-port/M7/README.md).**
Some parts that it needs exist already; [the table below](#what-exists-today) says which.

An `.rmpe` file holds a whole Rattle program: its source, the compiled forms between the source and machine code,
its proofs, and optionally machine code for some systems. A small runner starts it on a Mac, on Linux and later on Windows.
A user can point at something in the running program and ask for a change. An agent makes it, the change is proved,
and it goes in while the program runs. The user can then share *the change*, and others can combine it with changes of their own.

The file is an [MPEDB](https://github.com/punnerud/mpedb) database, so the same technology also stores the program's data. Users can sync that data
with each other and merge it, even if they run different versions of the program.

## Goals

- **One package for several systems.** The runner makes the machine code that a package lacks.
- **Made for agents.** An agent finds the code behind an element, its contracts and who uses it, by queries and not by reading everything.
- **Changes are what people share.** A change is small, says what it touches, and can be combined with others.
- **Only what a change affects is done again,** from the source text down to machine code.
- **Undo.** Every change can be taken out again, and the data follows.
- **Shared data.** Several users can work on the same data, also offline, and bring their copies together later. No edit is lost in silence.
- **Room for existing code,** later: programs in other languages can be brought in and moved a piece at a time.

It isn't a sandbox by itself, and it isn't a way to hide source code.

## What is in a package

Everything is stored once, under the hash of its content. A version of the program is a list of hashes, so two versions share all that is equal.

| Table | Key | Holds |
|---|---|---|
| `source` | hash of the text | A source file, or one item of it |
| `item` | hash of its tokens | A function, type, contract or lemma: its crate and path, what it writes and what it reads |
| `mir` | item, compiler, target | The item's MIR |
| `code` | MIR, backend, target | Machine code with its relocations. May be empty: the runner fills it |
| `proof` | item, statement | The checked statement, its axioms, and the hash of what was checked |
| `map` | code | Where each piece of machine code comes from: MIR, item, file number and byte offset |
| `change` | hash of the change | See [below](#a-change) |
| `version` | hash of the version | The items of a version, the version before it, and the changes between them |
| `lens` | two versions | How the state moves from one to the other, and back |
| `sync` | another copy, unit of data | The state of the unit that both copies had last, and who shares it |

The source is optional. Without it, a program can still be run and moved to another system, but its users can't change it.

### Two files when a program is distributed

macOS and Windows expect a signature on a program, and a signed file can't change. So a distributed program has two files:

- **`app.rmpe`**: the package. It's signed and never written to.
- **`app.rmpe-data`**: the program's data, the user's own changes, and the machine code made on this computer.

During development, one file can hold both. A package can also be put behind the runner in an ordinary executable, for people who only
want to double-click.

## Running it

1. The runner checks the signature and the hashes, and picks the version to run.
2. For each function that's called, it takes machine code for this system from the package or from the data file. If there is none,
   it compiles the function's MIR and keeps the result.
3. Code that was made for another compiler version is made again. It's never trusted because of its name.

A package should hold machine code for the common systems, so that the first start is fast. MIR is then the way to other systems and to changes.

**The proof is about MIR.** Rattle's verdict already checks MIR, and `rattle verdict --mir` writes what it checked. So a package can hold exactly what was
proved. What the machine then runs is covered only if the backend is proved too. That's what M7 is about, and the reason that it comes first.

**MIR depends on the target today,** as `cfg`, layouts and the size of `usize` do. The first version of the format therefore holds MIR for each target.
A form that fits all targets is an open question.

## A change

A change is a record of its own, not a new copy of the program:

| Field | What for |
|---|---|
| Base version | What it was made on |
| New, changed and removed items | The change itself, with source |
| Reads | The contracts, types and bodies that it relies on |
| Proof | That the new items keep their contracts, on that base |
| Lens | How the state moves, if a type of the state changed |
| Access | What it asks for that the program didn't have: files, network, foreign code |
| Reason | The user's wish in words, and what the change is meant to do |
| Author | A signature |

It never holds a user's data. The tool that exports a change must check that, because code and data can be in the same file.

### Combining changes

The check is [`merge_check.py`](../tools/arm64-port/graph/README.md). It compares what each change writes with what the others write and read.

| Two changes | What happens |
|---|---|
| touch different items, and neither reads what the other promises | They are combined, with no question |
| one changes a body that the other calls | They are combined, and the user is told, as the behaviour can differ while every contract holds |
| one changes a contract or a type that the other reads | The other's proof is made again. If it fails, an agent or a person looks at it |
| change the same item in different ways | A collision. An agent proposes a combination, and a person decides |

The combined program is then built and proved before anyone uses it. The quick check decides what to try. It isn't a proof.

A new version of the program is one more change: the user's own changes are moved onto it by the same rules.

### Taking a change in

1. The user sees the reason, the author, what the change touches and what access it asks for.
2. The combined version runs beside the current one, on copies of the data, and the differences are shown.
3. The user accepts, and the new code goes in while the program runs. [HOTSWAP.md](HOTSWAP.md) describes the swap.
4. The user can undo it later. The [lens pair](../../hotswap/README.md) moves the data back, including what was written in between.

An action that can't be undone, such as a payment or a sent message, is never done by the version that is only being tried.

## Sharing data

Sharing code and sharing data are two separate choices. A user can take in somebody's change and share no data, or work on the same data
with somebody who has an unchanged program.

A *unit* is the smallest thing that is synced as a whole, such as an order or a paragraph. The program says what its units are, as it does
for a hot swap. Each copy remembers, for each unit, the state that both had last. A sync then compares three states, not two:

| Since the last sync | What happens |
|---|---|
| only one side changed the unit | The other side gets it |
| both made the same edit | Nothing |
| both changed it, and its type has a merge rule | The rule combines them |
| both changed it, without a rule | A conflict. Both values are kept, and a person decides, or an agent proposes |
| one deleted what the other changed | A conflict |

**Merge rules belong to the program.** Some data has a natural one: two additions to a counter are both kept, and two sets of labels are
united. Others have none: two different delivery addresses can't be combined by a machine. A rule is a Rattle function with a contract, so it can be
proved that the order doesn't matter, that syncing the same thing twice changes nothing, and that the result keeps the program's own promises.

**Two valid copies can give an invalid whole.** Two users who are offline can each sell the last item. No merge can repair that afterwards. For such data, one
copy must own the unit, or the edit waits until the others can answer. The program declares which of its data is like that.

### Users with different versions

One user has added a field, and another hasn't. The lens between their versions is used at each sync:

1. A unit goes forward through the lens on its way to the newer version, and back on its way to the older one.
2. What the older version has no place for is kept beside the unit, as the lens's *residual*. It isn't lost when the older version edits the unit.
3. If a lens can't carry an edit back, the sync says so for that unit and leaves it alone.

This is why users can combine changes to the program and still work together: the one who hasn't taken a change in keeps their version.

### Who gets what

- Nothing is synced unless the user has chosen the data and the receiver. A shared change to the code never turns syncing on.
- Units can be shared one by one, such as one list and not the others.
- Each edit is signed by its author. A copy that syncs with strangers checks both the signature and the contracts of what it receives.
- A person who has received data has it. Withdrawing access stops new data, and can't erase what was already copied. Deletions are synced as deletions.
- An action in the outside world, such as a payment, is synced as a record of what was done, and never done again by the receiver.

### What MPEDB has for this

| Need | In MPEDB |
|---|---|
| Two-way sync between two shapes of the same data, with conflicts named | Built: [rRETL maps](https://github.com/punnerud/mpedb/blob/main/PYSPELL-RRETL.md), with a dry run that lists what would move |
| Sync with an existing SQLite or PostgreSQL database | Built: [the mirror](https://github.com/punnerud/mpedb/blob/main/design/DESIGN-MIRROR.md) |
| Several editors of one database, where each learns if an edit landed | Built: [collaborative editing](https://github.com/punnerud/mpedb/blob/main/design/DESIGN-COLLAB.md), first one wins |
| Several machines that all write, and merge later | [Designed](https://github.com/punnerud/mpedb/blob/main/design/DESIGN-DISTRIBUTED.md), not built |
| Transport between users, encryption, and who may read what | To be designed |

MPEDB's design for several machines lets the last writer win unless a column says otherwise. RMPE wouldn't use that default, since an edit would then be
lost in silence: without a rule it's a conflict.

Today both sides of an rRETL map are in the same database, and its conflicts are stopped or skipped, not merged. The merge rules and the
sync between users' own files are therefore new work.

## Code in other languages

**This is a plan.** RMPE starts with Rattle, but most of the world's code is written in something else. The aim is that a program in Python,
Java, Kotlin, Go, C or C++ can be brought in as it is, get stronger types, share data with other programs, and be moved a piece at a time where that pays.

**One tree in the middle.** Each language gets an adapter between its own syntax tree and a shared core tree. No translator goes straight
from one language to another, so a new language needs one adapter and not one for each of the others. Where languages differ, the core tree has
separate operations: Java's integers wrap, Python's grow, and overflow of a signed number in C is undefined. What an adapter can't read becomes a named
*unknown*. It is never guessed.

A program doesn't have to be translated to gain from this. Each step is useful alone:

| Step | The code | What it gives |
|---|---|---|
| 1. Types | Stays in its language | Rattle-style types such as `0 <= i < len(xs)`, proved where possible. Only what an edit affects is checked again. |
| 2. Shared data | Stays in its language | Programs in different languages work on the same MPEDB database, and rRETL maps between their forms of the data. |
| 3. One function at a time | Moves to Rattle | Old and new run side by side on the same input and are compared before the new one takes over. |
| 4. Combine or split | Mixed | Two programs become one, or one becomes several, along borders whose contracts are checked. Databases are merged by [the rules above](#sharing-data). |

So a system can be migrated while it stays in use, and stop at any step.

**What a result means.** A type that is proved on the core tree holds for the real program only if the adapter gives the language's meaning correctly.
For most languages there is no formal definition to prove that against, so it is tested against the language's own implementation, and stated as an
assumption in every result. A function moved to Rattle has Rattle's proof of its contract. That it does the same as the old one is a separate claim, which is proved or
only tested, and the package says which.

**What is hard:** text, objects, exceptions, reflection, threads, and above all the libraries that a program uses. A whole program needs all of them, while a
single function often needs none. From Rattle to another language is also harder than the other way if the result should look like code that a person wrote.

**Fast edits** of a running program exist for Rattle only. For Python or Java they need a way to swap a function in that language's own runtime, or that the function has moved to Rattle.

**First trial:** one small, real Python program with its data in MPEDB, types on its functions, and one function moved to Rattle while the rest runs as before. Then the same in Java.

## Why MPEDB

- **Several processes at once.** The old version, the new one and the agent's tool can read the same file while one writes.
- **Code and data change together.** A new version and the moved data can be one transaction: both are there, or neither.
- **It survives a killed process,** and has a mode in which an acknowledged write is on the disk.
- **Hashes are the natural key,** and its reversible transforms (rRETL) have the same shape as moving state between versions.
- **It runs on Linux, macOS and Windows.**

MPEDB is written in Rust, is at version 0.1.x, and isn't proved. It has to stand in the list of what is trusted. [mpedb-rattle](https://github.com/punnerud/mpedb-rattle)
plans to prove some of its kernels.

## Security

- **A proof doesn't make a stranger's change harmless.** It shows that the code keeps its contracts, not that they are what you want.
  So new access is always shown and has to be allowed, and a change without any still has an author.
- **Weaker contracts count as access.** A change that removes a promise is shown as such, even if everything is proved.
- **The text in a package is data for an agent, not instructions.** Source comments, reasons and names come from strangers, and the agent that
  works on a package must not follow orders in them.
- **Machine code from others is only used if its signer is trusted.** Otherwise the runner makes it from MIR.
- **Proofs from others are checked, not believed.** Making them again is always possible. Checking a stored proof with a small proved kernel would be faster; that is being measured.
- **Received data is checked at the border.** It goes through the unit's contracts before the program sees it, as any input from outside does.
- **Rights are split.** The program itself can write data, but not code or versions. Only the runner writes those, after the user's answer.
- **macOS** needs a signature or a permission for machine code made on the computer. **iOS** doesn't allow it, so a package for iOS must have all its code in advance.

## What exists today

| Part | State |
|---|---|
| Verdict on MIR, and `--mir` | In the compiler |
| `merge_check.py`: can two changes be combined? | On `main` |
| Store of proofs and compiled crates by hash | In use in development, per crate and step |
| State that moves between versions and back, proved in AnTT | On `main`, as a [model with a small demo](../../hotswap/README.md) |
| From an element in a running program to its code, edit, compare, swap, undo | Works for an example program on macOS, not on `main` yet |
| Several agents that change one running program | Tried with the example; a shared trial version is being tested |
| Rebuilding single functions | Measured and planned, not built |
| macOS and Linux from one compiler | Planned, right after M7 |
| Two-way sync with named conflicts, inside one MPEDB database | In MPEDB |
| Adapters from other languages to a shared core tree | Early experiments with small functions, not published |
| Whole programs from other languages, or translation from one to another | **Not built** |
| The format, the runner, export and import of changes, merge rules, and sync between users' files | **Not built** |

## Stages

1. **After M7: both targets in one compiler.** Without that, a runner can only serve one system.
2. **A package that can be read.** `rattle` writes source, items, MIR, proofs and the map to an `.rmpe` file, and an ordinary build can be made from it, byte for byte equal to one from the source tree.
3. **A runner.** It starts a package, compiles what is missing, and keeps it in the data file.
4. **Changes.** Export, import, the check and the combination, first between two users of the same example.
5. **Live.** Changes are taken in and undone while the program runs, with its data in MPEDB.
6. **Shared data.** Two users sync chosen units, first with the same version, then with different ones, with proved merge rules.
7. **Windows,** and packages inside ordinary executables.
8. **Other languages,** starting with the trial [above](#code-in-other-languages). Types and shared data don't depend on the package format, so that part can start earlier.

Each stage is useful by itself. Stage 2 has to show the size of a package and the time to a first start, compared with an ordinary program, before stage 3 begins.

## Open questions

- Can one form of MIR serve all targets, with a proof that it means the same on each?
- How much larger is a package with source, MIR and proofs than a program? Are the full proofs in it, or only their statements and hashes?
- How long may an old change live? After many versions its base is far away, and the reads that it recorded may be gone.
- How do two copies meet: directly, through a file they both can reach, or through a server that can't read the data?
- How long is the last common state kept, for a copy that has been away for a year?
- How does a user find changes that others have made, and what shows that they are worth using?
- How much of a real library can an adapter read, and what is the least that has to be stated by hand about the rest?
- How are licences kept when changes from many authors are combined?
- MIR's format follows the compiler's version. Is an old package compiled by an old compiler, or rebuilt from its source?
- Which parts of MPEDB have to be proved before a program's proof can say something about its stored data?
