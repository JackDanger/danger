# fixtures/copies: module applications

A small Agda development, written for this purpose, in which modules with parameters are applied in the ways the copies pass (`src/copies.rs`) has been seen to meet.
`Param` declares a data type, an indexed data type with a parameter of its own, a record, a data type with no constructors and functions over them.
It is applied once (`Once`), twice at different arguments in one module (`Twice`), through a module that re-exports it (`Through`, `UseThrough`), at an argument that is itself a copy (`AtCopy`), with `using` and `renaming` (`Renamed`), inside a type and inside a term (`LetOpen`), and inside a module with parameters of its own and under binders (`Under`).
`ParamF` is applied at a λ (`AtLambda`); `DepParam`, whose record and data types depend on their parameters, at a λ that their types apply (`DepUse`); `Param2` with its two parameters swapped, from a module with parameters of its own (`Perm`, `UsePerm`).
`Short` passes a copied type former as a function, short of its parameter.
`AtValue` applies a module at a record-constructor value from which a copied type projects.
`Param2` opens a record of its own publicly, so that `UsePerm`'s copattern definition names the fields by their second names.
`EmptyCopy` uses the copy of the constructor-less type, which nothing can resolve, beside its original.
`InnerOpen` has inner modules that open the fields of one parameter publicly (the last one, except in `Twin`), and `UseInnerOpen` re-exports it from a module with a parameter of its own, the inner modules still to be applied.
The copies of those fields (and of `same` and `twin`, which Agda treats like fields) take the re-exporting module's parameter, then the inner module's parameters up to the record, then the record, and Agda's clause for each leaves the middle ones out (`src/dropped.rs` writes them in).
`Inner`'s `a` is itself a `Box`, so the record argument `b` is not the first binder of the record's type.
`UseInnerOpen`'s second re-export, `ReF`, applies the module at a function type, so that a copy whose result is the module's type parameter takes one more argument, a `Pack ℕ f2`: in `Packed`'s copies the record argument is then not the last binder of its type.
`Tagged`'s parameter `x : A` has the module's type parameter as its type, so in a copy at `A := ℕ` its type is a named type where the original's is a variable.
`Celled` opens a `Cell`, a record that itself opens its field's record publicly: the copy of `Cell`'s own `get` names its record argument `c` where Agda names the original's `r`, so names do not show which binder is the record.
`Twin` and `TwinL` have two parameters of the record's own type: `Twin` opens the first and `TwinL` the last.
Under `Re`, `Twin`'s copies name `Twin`'s own `get` and `inner` as their originals, whose binders are `Twin`'s parameters, and `TwinL`'s copies name `Cell`'s.
`Neighbor` has an inner module with a parameter of the record's own type right before the record it opens, hidden in one variant and visible in the other: with the visible one taken for the record, the copy's clause as Agda stores it type-checks too, with another value.
`NoParams` has such copies of the field of a record without parameters, one beside a neighbor with a field of the same label; `HiddenRecord` has them with the record argument hidden or an instance argument; `Inlined` has ordinary functions with an INLINE pragma whose bodies look like such copies.
`FunCopy`, one file of nested modules, has copied FUNCTIONS whose signatures the converter writes differently from their originals': `User`, which opens `Sem` through `Defs`, has a parameter `okS` of its own beside `Sem`'s hidden `okS`, so its copies of `semOf` and `twice` get the hidden one explicit, and the copies in `I`, which applies `User`, differ the other way round (`src/eta.rs` writes their clauses out; the tool's README says why).
Its three closing equations are proved by `refl`.
Not here: a copy the pass refuses (the unit tests of `src/copies.rs` have each refusal), a higher inductive type, a level-polymorphic module, and Agda's cubical flags.
No builtin is used, so that emitting does not depend on where Agda keeps its primitive modules.
Most modules end in equations proved by `refl` whose sides compute through the copied constructors, fields and functions: Agda checks them here, and AnTT checks their translations, so a copy wired to the wrong original fails to check rather than passing unseen.

`agda/` holds the sources and the library file, `dumps/` one dump per root module.
`fixtures/redump.sh` makes the dumps again on a machine with Agda 2.8.0; it keeps only the `(begin)`, `(entry …)` and `(end N)` lines, because Agda's progress lines hold paths of that machine.

The test `the_copies_fixture_emits_the_library_antt_s_fixture_gate_admits` (`src/main.rs`) emits from these dumps and compares the result with `fixtures/surface/libraries/agda2antt-copies/src` at AnTT's top level; each module there is the emitted text below the fixture gate's `-- expect: accept` line.

`UsePerm`'s uses of `untag` name the module application's own copy of it, with its arguments written, not `Param2.untag`.
Under `--no-forcing` the clause of `Param2.untag` has a dot pattern before its matched argument, and Agda does not treat such a function as projection-like (for a projection-like function a use through a module application names the original, with its parameters dropped).
The copies pass resolves the types in both cases.
