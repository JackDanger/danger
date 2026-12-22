# The specializer

Generic code is shared. Given fuel, this makes copies of it for the arguments that it is called with, and inlines small callees. It does little else, so that this usually costs about as much as copying the code.

1. **Decode.** Each function's MIR is read once, into flat instructions (`code.rt`).
2. **Walk.** One walk over those makes an *instance*. It substitutes the arguments and copies in its small callees, which were finished first. On the way it folds constants, and sends each `return` of an inlined `Option` or `Result` straight to the arm that the caller's `match` would take.
3. **Sweep.** A variable that is set only to be returned is returned at once (`sweep/tails.rt`). Then what nothing uses is dropped.
4. **Emit.** `compiler/backend/codegen/quick` reads the instructions. For any other backend, `pack.rt` writes them back as MIR, where values of one type that aren't scalars take turns in a local.

An unaligned load or store has to go straight through a pointer. A function with one that names a part stays shared. So does one that opens or upcasts a `dyn` by `with_witness`, and one with a masked load or store, a gather or a scatter.

The function that reads a trait's constant isn't walked. At a known impl its instance returns the value, if that is a scalar of up to 64 bits (`graph/constants.rt`). Otherwise it stays shared.

A coroutine is first written as a plain function (`../common/resume/`), where one switch in nested blocks jumps to the label. Its `drop` jumps into one chain of drops in the same way. One that is too large stays shared (`compiler/limits`).

A call with no operands that gives a truth value, or a value whose variant is tested, is a *guard*. A trial walk inlines only those, and the callees that it drops are neither finished nor bought as exposed copies (`finish/guards.rt`).

Generic code behind a `dyn` or a function pointer stays shared, unless the policy `buys_exposed` (`policy/exposed.rt`). Even then, a callee is bought whole or not at all, and a `dyn`'s generic method isn't bought.

## Fuel

A fuel of N gives each function that isn't generic N times its own size to spend, counting it as 64 instructions longer. Instances earn none. With no fuel, no function is changed.

- **A function pays once for each instance that it reaches,** whether or not another has made it. If it can afford them all, it gets them all. For that, the first copy of each generic function is free, up to N²/4 instructions, so that a short function can call a library that is generic throughout.
- **Otherwise it buys the most deserving first,** and calls shared code for the rest. Each caller splits its claim among its callees, and favors those in loops and small ones.
- **Large purchases are shared.** Where a callee reaches more than the function's fuel, or a cycle more than is left, its claim is rounded down to a power of two. A callee that only wraps a few such passes its claim on to them, and one outside a known cycle whose own code costs more than the rounded claim is bought as usual. What a claim buys is worked out once, and for a cycle it starts from the same member wherever the cycle is entered. A cycle is only found if it reaches at most 16 times that. Past this, each member that is entered has a purchase of its own.
- **A copy's name settles its code.** It has the function, its arguments and, if it calls shared code, what each of its calls runs or which purchase it belongs to. So buyers share copies without affecting each other.

A function's code therefore depends only on what it reaches, and not on threads or on other functions. So an idle thread can specialize a function again, drop that code, and take some of the instances that wait below it (`session/schedule.rt`, which `../../build/specializing/` and `../../build/objects` share). `policy.rt` and `policy/` make the choices, though `finish.rt` prices an inlining and may refuse it. No choice can make code wrong.

Looking at what a callee reaches isn't paid for, and what it meets stays in memory. So one look goes at most 16 times as far as the fuel, and twice as far where the fuel is large. What a caller's looks keep grows with its size: under one of 500 statements, a tree of instances that never runs takes about a second and 900 MiB.

The instructions that are specialized come to at most N times the size of the functions, with their 64, and N²/4 for each. Under `buys_exposed`, a function has as much again for the callees that it exposes, and more for each static that it names. Inlining may add a constant factor, since each of a function's calls has some room of its own. In a cycle of small functions one member stays a call, and inlines the others (`finish/cycles.rt`). Evaluating a term and measuring a type each have a fixed limit. Fuel doesn't count decoding a callee, which each of a crate's threads does for itself.

Everything below a shared call runs shared. So speed falls off a cliff where a short function can't afford what it reaches, even with its first copies. It also does where arguments nest over 120 deep, and past two turns of polymorphic recursion.

Build time goes by the square of a chain of `||`, or of nested blocks that each end by leaving the next, since each level links the earlier exits again. A whole build with 1,000 terms takes 20 ms, and with 10,000 about 190 ms.

## What is proved

`../../build/specializing/` builds an executable that `IsBuiltFrom` its crates, for any `RuntimeConfig`. That is proved down to this crate's functions and those of `compiler/backend/codegen/quick`. A verdict calls it by default.

It has four steps, which run in one process: `compile_crate`, `compile_rest`, `link_parts` and `executable_for`.
Only tests call them one by one. The command calls `build`, which does the same work with the whole program as one part.

- **An instruction listing means MIR** (`IsCodeOf`). So `compiler/backend/codegen/quick` lowers that function and `pack` rewrites it, and the new program is only a ghost.
- **An instance is a version of its generic function** (`IsVersion`), in the relation that the MIR optimizer's proofs use. Each step is proved by the rules of `Follows`, in which either side may step alone.
- **A descriptor may lead to a copy.** A build of the whole program buys copies of exposed callees, and `main`'s thunk makes their descriptors. The last step checks that each copy and all that its description names are there.
- **It keeps to the limits on inlining** in `../optimize/README.md`. So storage stays, and `compiler/backend/codegen/quick` drops what nothing reads. It also doesn't inline a `wait` beside a request for pages, a thread or a late table, though no theorem needs that.
- **Fuel and policy aren't trusted.** Changing nothing meets every contract, so `tests/corpus` has floors on what is changed.
- **A build may fail, abort or not end.** The verdict fails if the specialized program misses a limit. It also fails for a function that no proved backend takes.
- **A note on a function that was left as it is guesses the reason** from its form afterward, and may name two.
- **A thread reads only what it needs.** It lists the bodies that it decoded, the statics whose values it read and the declarations that it was lent (`lender.rt`), and the last step checks them against the program.

| Folder | What it has |
|---|---|
| `theory/` | `AreSpecialized`, the meaning of a listing, and `declaring_stands_in`, which `executable/` uses. Its tests have an example and refute wrong outputs |
| `rules/` | The rules for decoding, building and walking |
| `passes/` | The theory of sweeping, packing and summaries |
| `../common/resume/` | A coroutine as a plain function, with the proof that both have the same tree. `../optimize` uses it too |
| `executable/` | `fast_build`, from what the driver ensures to `IsBuiltFrom` |
| `../../build/specializing/` | The build, on any number of threads |
