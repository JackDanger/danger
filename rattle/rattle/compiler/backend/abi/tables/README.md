# Tables at run time

Generic code is compiled once, and reads sizes, offsets and methods from tables. This folder has those tables, and the runtime that builds them.

## Big ideas

- **The compiler emits a recipe for each item.** A recipe is a list of steps, as constant data. One small runtime follows it on first use, and caches the table.
- **Each table exists once, and is never freed.** So it can escape anywhere, and comparing tables is comparing addresses.
- **A table is a key and what the recipe worked out.** The key is the recipe and its arguments. The rest is a function's slots, a type's layout, an impl's parts or a vtable's methods.
- **A function fills its slots on its first call,** and has slots only for what its code reads. Its body builds nothing, unless it opens a `dyn` or calls one's generic method.
- **A type is named first and laid out later.** So one that contains itself through a `Box` doesn't loop.
- **Nobody blocks, and a race wastes no room.** Any thread can finish what another began, though it first pauses briefly. There are no system calls.
- **Nothing recurses.** The runtime goes down to what is missing, and keeps only the end of its path. Finished work is in the tables, so it can always start again from the top. It needs one page of stack, and keeps nothing more than 128 bytes below `rsp`, so C's signal handlers may interrupt it.

## Reading order

| Library | What it has | Read |
|---|---|---|
| `model` | What compiled code sees | `Table`, `Requests`, `Prepared`, `Reads`, `Queries` |
| | What a recipe means | `Steps`, `Recipe`, `Encoding` |
| `recipes` | The crate that writes recipes | `src/format.rt`, `src/slots.rt` |
| `linking` | From a link's definitions to the recipes that the runtime expects | `specs/Loaded` |
| `runtime` | The procedures, in a structured assembly | `Routines`, `Protocol`, then `Proofs/Routines` |
| `cache` | The cache as the refinement statement sees it | `Instance`, `Reads` |
| `assembly` | From the procedures to x86 | `Compile` |
| The crate | The runtime as an object | `src/routine.rt`, then `lemmas/Running` |

## Why the runtime isn't in Rattle

It runs where MIR takes no step, on memory that MIR can't see. Written in Rattle, its memory, calls and atomics would be MIR's, and hiding them would take a second theorem about the whole machine with threads. That theorem would also have to hold for programs that aren't proved yet. So it's written in a small language of words and counted loops, whose procedures don't depend on x86.

`listings/` has AnTT print the compiled procedures as Rattle constants, during the build. That is an exception to our rule against text for interop, and saves writing the runtime twice. It isn't trusted, since the crate's proof compares those constants with the originals.

## Limits

- Nothing is proved of when there is room. The proof lets the runtime run out wherever MIR reserves tables, so only tests show that it doesn't.
- Nothing is proved of progress. Each loop counts to 2^62 and then runs out of room, so only tests show that it ends sooner, and that nobody blocks.
- An item whose recipe is too large is a compile error. That takes about 21,800 variants with no fields, 9,300 with written discriminants, or 4,300 with a struct each. It takes about 21,000 scalar fields, 5,400 of distinct types, or 16,300 distinct generic calls.
- The cache's size is fixed by `--table-space`, 256 MiB by default, and is at least a page. Tables take at most 32 GiB of it.
- A function with slots runs out of room as it starts if its arguments nest deeper than twice `max_type_depth`. Witnesses count, so bounds that chain through several impls can reach that before a type reaches `max_type_depth`. No table can nest deeper than 32,766, and no layout or part deeper than 65,535.
- A function also runs out of room as it starts if one of its variables has a type with no layout, even in a branch that doesn't run.
- A method whose generic arguments are too deep runs out of room as its slot or vtable is filled, so a call needs no test. MIR aborts only when it is called.
- Each call of a `dyn`'s generic method takes a lookup, and so does opening a `dyn`.
- The copies behind a `dyn` or a pointer build their tables before `main`, even if they never run: one for each generic type that a copy names, up to 4,096 a copy, and 16,384 for all copies of over 254. With a small table space, that can overflow at the start.
- An opening has a table for each hidden type and each table around it. So a function that keeps values of n hidden types at once may build a table for every combination that it meets, and 20 over two types can fill the default cache. Its recipes grow with the square of n, and more than 240 are a compile error. `--max-type-depth` doesn't move that: with a smaller one, fewer run out of room as the program runs, and with a larger one more than 240 are still refused.
- Laying out an enum with written discriminants takes linear time if they rise and the longest gap follows the last, or if all are in the lower half of the tag's numbers. Otherwise it may be quadratic. Shared code finds a tag's variant by halving if they rise, and otherwise tries each.
- Scalars, types with no parameters and plain functions' descriptors are constants. An impl with no parameters is in the cache.
- The start code fills in a static's `dyn`s and generic functions. So a library's statics can't hold any, since it has no `main`.
- A type with no parameters that has no layout is a compile error, even if it is unused. So is an item too large for a recipe, as `compiler/limits` says.
