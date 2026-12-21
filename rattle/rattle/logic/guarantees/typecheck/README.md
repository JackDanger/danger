# MIR's type checker

The type checker says what a backend must compile. It checks each item alone, with its generic parameters unknown. So code that passes never computes with a parameter or names its fields, and can be compiled once.

It also demands a panic right after the system call `"report"` (`Reports`). `logic/reordering/src/Proofs/Reports.antt` proves from that that a thread which has reported does nothing else.

The machine doesn't use it. It is trusted, since `IsVerified` names it.

Read `Headers`, `Items` and `Kinds`, and then skim `OpenTerms`, `Scalars`, `Rvalues`, `Vectors`, `Bodies` and `Reports`.

## Not modeled

- A check of a whole program against its headers, and a fast one: this one takes exponential time on deeply nested enums.
- What a `dyn`'s type fixes, which MIR doesn't record. So in a bound, any part of a table but its `Self` matches any type. With a wrong witness the call can fault, or abort with `type_overflow` (`../tests/src/HiddenParts.antt`). A bound that names the hidden `Self` needs `with_witness`.
- A theorem about the type checker. It doesn't check that a local is assigned, that a body returns, most `transmute`s' sizes, that a generic count of lanes fits a bitmask, or the types in a call through a pointer, since each of those faults. Nor does it check that a type is small enough, or see a type that contains itself or is an invalid vector only in some instance, so code that passes can still abort with `type_overflow`.
- A bound that gives a generic associated type's value at a type argument, or a bound on such an argument that names `Self`.
- Which trait each part of an opened `dyn` of several is for. So such a part passes as any trait's witness, and its own parts as any type or witness. A wrong one can fault, or abort with `type_overflow` (`../tests/src/OpenedBundles.antt`).
