# recursion-audit

A stack overflow aborts the process: `antt check` exits with "has overflowed its stack", and a program that links AnTT dies with it.
So a recursion that goes as deep as its input should check the stack budget (`crates/antt-terms/src/stack.rs`) before it goes deeper, or be a loop.
This tool lists the recursions of `antt-terms`, `antt-judge`, `antt-proved`, `antt-proved-kernel`, `antt-proved-store`, `antt-elab`, `antt-text`, `antt-refiner`, `antt-tactics`, `antt-tree` and `antt-values` that neither check it nor are excused with a reason.
It cannot tell how deep a recursion goes.

`devloop.sh` runs it, and fails if it lists a cycle, a late check or an entry that excuses nothing, or cannot tell.

## What it does

It reads the LLVM IR of these crates, built without optimization, so that nothing is inlined but what is marked `#[inline(always)]`, as the stack checks are.
That is the call graph after monomorphization: drop glue, derived impls, closures and the standard library's adaptors are in it, as these crates instantiate them.
From the graph it takes out:

- every function that **checks the stack**.
  Such a function names `antt_terms::stack::stack_address`, which is what `StackBudget::exhausted` compiles to, the `stack_address` of another of these crates, or a function named `probe_stack`.
  Or it names a small helper of the crate that does one of those and is named `probe`, `gives_out` or `descend`, or is `termmap::Steps::step`.
  The program and the list say that such a function *asks*.
- every function that `allowed.txt` **excuses**, each with what bounds the recursion that it stands in.

It prints each cycle that is left: every function of AnTT's in it, a closure under the function that it is written in, and up to four of the functions that enter it.
For a cycle of drop glue or of the library's impls alone, it prints those that name a type of AnTT's.
A cycle that is wholly the standard library's or `serde_json`'s (a sort, a B-tree) is excused by an entry that begins with `whole cycle: `, which takes nothing out of the graph: so a type of AnTT's that nests through a `BTreeMap` is still seen.

Then it holds each function that checks the stack, and stands in a cycle, to checking first: on every path through its body, before it names anything of that cycle.
An entry that begins with `asks late: ` excepts one call, `FUNCTION -> CALLEE`.

It also prints each entry of the list that excuses nothing.
Its last line has four counts, for a program to read: the cycles, the names printed in them (`functions`), the functions that check late, and the entries that excuse nothing (`idle`).
It exits with 0 if it printed none of the three, with 1 if it printed some, and with 2 if it could not tell.

## If it reddens your change

In this order of preference:

1. Make the recursion a loop with a work list.
   A fold over a tree (an `any`, an `all`, a `find`, a `collect`) almost always can be: `Shape::walk`, `clauses::pat_walk` and `ast::Cof::any` are such loops.
   A `Drop` or a `Clone` must be: neither can refuse.
2. Have it check the stack as its first statement.
   While a declaration is being checked: `st.probe_stack()` with the store in hand, `el.metas.probe_stack()` with the elaborator.
   It unwinds, the declaration's task catches that, and the declaration is refused.
   It does not count against the step limit.
   Elsewhere nothing catches an unwinding: hold the `StackBudget` and return an error, as the parser's `probe` and `incr/key.rs`'s `gives_out` do.
   Or catch it yourself and return the error, as `termmap::outside_a_task` does for the term passes that the session runs outside any task.
3. List one function of the cycle in `allowed.txt`, if the depth is bounded in fact: by a constant, a logarithm, fuel, a limit of the system's.
   Say by what.
   "An earlier pass with larger frames went down the same input" is not such a bound: the function may start lower on the stack than that pass did.
   "It is a known fault" is not one either.
   Or list it if the cycle is not there, or if the check is there and the tool cannot see it: say which.

## What it cannot see

- **Who is called through a function pointer or a vtable.**
  It takes a function to call whatever it names: a function whose address it takes, a vtable and through it the vtable's slots, what `write!` puts into its arguments.
  It adds an edge from each function to the closures written in it.
  So it sees a cycle through a `dyn Trait` method, a table of function pointers, a hand-written `Display` or a derived `Debug`, where some function of the cycle names the next.
  It does not see one whose pointer was made outside the cycle: a struct holds a `&dyn Fn`, a function calls it, and the closure calls that function; or the drop of a tree of `Box<dyn Trait>`, whose vtable the builder named.
  And it sees some cycles that are not there (a function that hands its closure to a pass that checks).
  To take a call through a pointer to reach every function of its type was tried. It joins a twentieth of the three crates' functions into one cycle, which says nothing.
- **Whether the check can fail.**
  It trusts the name `probe_stack`: one that does nothing counts, and `clauses::Types::probe_stack` may be empty for an oracle with no budget.
  It cannot tell `StackBudget::UNLIMITED`, nor an answer that is thrown away.
  (The helpers' names are not trusted alone: each must check somewhere in its body.
  Whether on every path, a reviewer reads.)
- **What another crate instantiated, or alone instantiates.**
  A debug build shares generics, so the drop glue of `serde_json::Value` is not in these crates' IR.
  A derived `==`, `Clone`, `Hash` or `Debug` is `#[inline]`: it is there only where these three crates use it, not where a program that links them does.
  For that reason no public type that the list excuses because its `Drop` is a loop derives an `==`, `Clone` or `Debug` that recurses.
  Each such impl is written by hand as a loop, so that it is in the IR whoever uses it; or it copies only an `Rc`; or the type has none, and a `compile_fail` example in its doc comment holds that.
  Nor is the conversion machine over another crate's `Flex` handler: `antt-elab`'s is read.
- **A cycle that leaves the three crates and comes back**, through another crate that is not read.
- **What an entry of the list comes to excuse later.**
  An entry takes its function out for good.
  For the drop glue of a type with a hand-written `Drop` that means: a new field that the `Drop` does not empty brings the recursion back unseen.
- **The other crates**, and what they hand the kernel as a pointer (the first kind above): a native extension's trait objects.

## Running it

```sh
tools/recursion-audit/audit.sh [DIR]
```

It builds the crates under `DIR` (default `target/recursion-audit` under AnTT's root), apart from other builds' products, and runs the tool on them: about two minutes and 2 GB.
It needs `rustfilt`, `llvm-cxxfilt` or `c++filt` to read the symbols.
`recursion_audit.py --list-excused` also prints what each entry of the list takes out of the graph, for whoever reviews an entry.
