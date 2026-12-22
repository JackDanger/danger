# Loads of read-only statics

A load of a scalar from a read-only static becomes that scalar, a load of a short array or variant of scalars is built from them, and a test of a variant there becomes its number, so that the other passes can compute with them.

## Big ideas

- **The machine promises answers.** A static's block has a fixed id and start, and nothing can write a read-only one. `../common/theory` proves that of every run (`Proofs/Refinement/Expected.antt`), and a refinement may rely on it.
- **It runs first,** in a build of the whole program, **and after the optimizer,** there or by crates, when inlining and unrolling have shown which part is read.

## What to read

`theory/src/Folded.antt` states the theorem about programs, and `executable/specs/Folded.antt` takes it to `BuildsBeside`. `theory/tests/` has folds that the relation allows and folds that it refuses.

## Limits

- The pointer has to come from the assignments just before the load, or lie in a local that is never given another value. One that is passed to a function is forgotten.
- A part is found by fields and known elements, or as one of an array's first 256 scalars through a pointer to its start, in a function with no generic parameter that spells the static's type as the static does.
- A longer table that goes to memory or to a call in one piece stays a load, since a copy is cheaper.
- Dev and baseline builds, coroutines and the inside of a `with_witness` stay as they are.
