# The antt version

Run `../../env.sh antt check X86User` here. `../../x86/antt/README.md` says what antt is, what the check covers and how the text follows the Lean. In addition:

- The namespaces `User` and `Linux` are left out, except in `User.Step` in `Machine/Closed`.
- `n + 1` processors are written `suc n`, and the first is `Fin.first`.
- `Proofs/Basics` and `Proofs/Unfold` have no Lean file, and `Proofs/Tactic` and `Exec/Compiled` no antt file. Only Lean checks that each system call has a number.
- A project mounts this folder as `X86User` and `../../x86/antt` as `X86`. `unfolding X86User.Proofs.Unfold.all` lets `refl` parse an ELF file or run kernel code.
- The states of worlds and kernels, and postconditions, are in `Type 0`, so the state of a world cannot be a predicate, and a world cannot speak of all worlds.
