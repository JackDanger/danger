# Lemmas about the x86 model

The backends reason about numbers, a flat memory and whole instructions. The model of x86-64 and Linux has bit vectors, page tables and instructions that can stop halfway. These libraries connect the two. They are untrusted, and cover what the compiler emits: 64-bit user code, up to AVX2, and the AVX-512 of an `asm fn`.

| Library | What it shows |
|---|---|
| `words` | The model's bit vectors, integers and lists are the numbers and lists of `compiler/lemmas` |
| `arithmetic` | Its integer and vector operations, and their flags, are our functions on numbers |
| `floats` | Its float operations are `RattleIeee`'s |
| `decoding` | Its decoder reads given bytes as a given instruction |
| `execution` | A weakest precondition for one instruction, and its rules for loads and stores |
| `instructions` | The rules for general, vector and float operands, jumps, atomic accesses and a whole cycle of the processor |
| `process` | What a thread sees through its store buffer, and that each request has a reply while Linux's state is loose |

Each has its definitions in `src/` and its lemmas in `src/Proofs/`. `source` mounts the model itself, as `X86` and `X86User`.

A lemma's name keeps the model's spelling, so `toNat-zext` is about `toNat (zext n x)`.
