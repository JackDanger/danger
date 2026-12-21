# What AnTT's text cannot say must be a hole, never left out

The converter once left some things out of what it printed, without a word, and AnTT admitted the rest at another meaning:
a universe level as a data type's index or as a constructor's argument, a data type at another level inside its own declaration, and the marks of irrelevance (`.`) and erasure (`@0`).
Each is now a hole (`README.md`, "WHAT HAS NO PLACE IN ANTT'S TEXT IS A HOLE"), and AnTT admits no declaration with a hole in a type (`docs/elaborator/s5-metavariables.md` §5.7).

- `agda/LeftOut.agda`: levels and the dot. `agda/LeftOutErased.agda`: `@0`, under `--erasure`. `agda/LeftOutTakenApart.agda`: a marked record argument that a clause matches inside.
  Each has declarations marked "whole" beside the others, which have nothing of the kind and must come out with no hole.
- `agda/LeftOutUse.agda` imports four of the types and names their constructors.
  Were the constructors undeclared, AnTT would refuse the importing module's `import` line, and with it all its declarations.
  With the hole inside the declaration the names stay declared. AnTT admits `untouched` and refuses the four that depend on the types (`DependsOnUnadmitted`).
- `expected/`: the modules as they must be emitted. They are no part of a fixture library, whose modules must all be admitted; a unit test in `src/main.rs` emits the dumps and compares.
  The same test takes one constructor's entry out of a dump and wants a hole in its line.

`fixtures/redump.sh WORK left-out` makes the dumps again (Agda 2.8.0).
