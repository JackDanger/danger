# Lowering

Lowers typed bodies and items to MIR. It takes only what `known` has admitted.

| What | Stated in |
|---|---|
| A body | `compiler/body/specs/Lowering.antt`, by `specs/Lowers.antt` |
| A type, a thread local or an upcast | `specs/Items.antt` |
| A trait, an impl, a static or a foreign function | `specs/Traits.antt`, `specs/OfImpls.antt`, `specs/Statics.antt` and `specs/Foreign.antt` |
| The types and impls that no source declares | `specs/BuiltIns.antt` |

## What the proofs don't show

- The spec of the built-in types and impls transcribes the code. It doesn't show that they drop or call rightly.
- A static is shown to hold what its initializer returns only if that body `is_well_formed`, which the compiler [tests only in part](../body/README.md).
- C calls stay trusted: the bytes that cross are unstated, and any signature may be refused.
