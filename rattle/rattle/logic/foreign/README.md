# Foreign code

What a verdict says of a program that calls foreign functions: whatever they do, if each keeps its contract, the program's MIR keeps `main`'s claim. Read `Verified`. Of `Linking`, only `contents_of` is trusted, since the axioms cite it, as they do `linux_host`. So are `code_of`, `all_contents` and `all_linked`, in `../statements/src/Linking/{Programs,Staged}.antt`, and what those cite.

- **A foreign function has no MIR.** It is any tree, and the contracts are a hypothesis about those trees.
- **The logic's meaning of a contract is trusted here,** since `Keeps` uses it. `IsVerified` needs only MIR's semantics.
- **No contract is contradictory,** as a tree that overflows keeps any. So nothing catches a false one, and the verdict then says nothing of the real code.
- **A handle to a foreign value is abstract only to proofs.** None can make or copy one. But in the model it owns nothing, so an axiom that takes one speaks of any address, and not only of those that foreign code gave out. A reference to a struct of no size, as C's handles are often declared, has no such protection from `unsafe` code. Nor has your own private wrapper of a pointer, such as `struct Raw(NonNull<u8>)`, which a constant can forge by a `transmute`. Only `extern "Rust"` types are protected.
- **Only what a tree does is in the trace.** Real code also has memory, threads and system calls of its own.

`tests` has a tree that keeps a contract by reading through a reference.
