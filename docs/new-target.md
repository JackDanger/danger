# Add a target

A target is a processor under Linux. This page lists what one has to supply, in the order that a port
needs it, and what RISC-V has of it so far. Paths without a folder are under `rattle/rattle/`.

## Through LLVM

This is the short way. `tools/mir-llvm` compiles the same MIR for each target, so a port writes no
instruction selection.

| Supply | Where | RISC-V |
|---|---|---|
| A name for `--target`, and the `cfg` values that rustc gives it: `target_arch`, `target_os`, `target_env` and `target_feature` | `compiler/cli/src/arguments.rt`, `compiler/syntax/expand/src/conditions.rt`; for Cargo, `crates/dangerc/src/cargo/metadata.rs` and `cfg.rs` | `riscv64-linux`, as `riscv64gc-unknown-linux-gnu` |
| `std::env::consts` | `library/std/src/env/consts.rs` | yes |
| The triple, the data layout as clang prints it, and an instruction for `spin_loop` | `tools/mir-llvm/src/target.rs` | yes |
| The number of each system call, and a function for each one whose number, structs or flags differ from x86-64's, which `std` uses | `target.rs`, `runtime/runtime.c` | asm-generic's, as on AArch64, and two of its own: there is no `renameat`, and `sigaction` has no restorer |
| Program start, threads, thread-local storage, the return from a signal, and the two traps: `SIGILL` for a panic, `SIGTRAP` for no stack or memory | `runtime/runtime.c` | yes |
| A stack that can't be overrun silently: stack probes, or a guard that no frame steps over | `stack_check` in `target.rs` | a guard of 16 MiB, and a build with a larger frame fails, since LLVM 19 has no probes for it |
| The page size. The library is proved for 4,096 bytes | `runtime/runtime.c` refuses to start with another | yes |
| clang's processor and ABI | `tools/mir-llvm/compile.sh` | `rv64gc`, `lp64d`, without link-time optimization |
| The names in `#[target_feature]`, and what each implies | `tools/mir-llvm/src/features.rs`, `compiler/resolve/src/attributes.rt` | no: neither the names nor vector code. Portable code replaces the shuffles and carry-less products |
| `asm!`: register classes and what a block may change | `tools/mir-llvm/src/emit/asm.rs` | only the vector state that a block may change |
| Unwinding: a libunwind for the target | `tools/mir-llvm/runtime/unwinder.sh` ([unwinding.md](unwinding.md)) | no |
| Foreign code: a C library to link with | `--hosted` in `compile.sh`, `scripts/cargo-build.sh` | no |
| The name, the ELF machine and the runner | `crates/dangerc/src/backend.rs`, `backend/remote.rs` | `riscv64`, 243, `qemu-riscv64` |

## What makes it right

- **Values and control flow.** `tools/mir-llvm/differential.sh` runs its programs on every target and compares
  them with Rattle's own build. `crates/dangerc/tests/optimizer.rs` and `out_of_stack.rs` do so for `.dg`
  programs and for how a program ends. Add the target to each.
- **Memory ordering.** The machine that proofs use has no plain atomic access: a load acquires, a store
  releases. List the instructions that LLVM picks for each ordering, and check with herd7 that the target's
  model allows nothing more, as `proofs/litmus/` does for AArch64. qemu shows nothing here. Then run
  `scripts/arm-hardware.sh` or its like on a real processor. RISC-V has neither check.
- **System calls.** Compare every row of `src/system_calls.rs` with the target's headers. The test beside the
  AArch64 list fails if a row is on neither side. For RISC-V that comparison is missing. The runtime
  starts from AArch64's rows and changes the `O_` flags, `renameat` and `sigaction`.
- **A verdict.** It covers the MIR against x86-64's host, so the runtime has to make the target behave as that
  host ([power.md](power.md#aarch64-verdicts)). `backend::supports` refuses `--verdict` for a target until the
  three points above hold.

## A back end of Rattle's own

This is the long way. It gives fast debug builds, and builds without LLVM. `compiler/backend/arm64` is the example:

- an encoder for the instructions that it uses, and the calling convention (`arm64.rt`, `emit.rt`);
- registers for variables, by promoting stack slots after emission (`buf/promote.rt`, `buf/pack.rt`);
- an ELF writer, a start-up path and the runtime's functions (`linux_elf.rt`, `linux_runtime.rt`);
- the frames of its functions, for `tools/stack-depth`.

It has no proof. A verdict for a back end needs a model of the processor and a proof as x86-64 has, and that is
most of the work.
