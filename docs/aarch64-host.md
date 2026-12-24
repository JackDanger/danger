# An AArch64-hosted toolchain

## Built: the native route

`rattle/rattle/dev/aarch64-native.sh` builds a native AArch64 Linux `rattle` on an AArch64 Linux
machine, without an x86-64 host. It takes the fork's own ARM64 back end, not mir-llvm:

1. A trusted compiler writes every compiler crate's interfaces and MIR with
   `--target aarch64-linux`. The first one can be a released x86-64 toolchain's `bin/rattle` under
   `qemu-x86_64`. With `--library`, the script first builds the checkout's compiler over that
   toolchain's older library, as `dev/seed.sh` does.
2. Cargo builds antt, its facade and `antt.shims` natively as `libantt_facade.so`: the bootstrap's
   image as a shared library, with glibc's `memcpy` in place of the x86-64 `memory.rs`.
3. `rattle arm64-link --target aarch64-linux --image libantt_facade.so` links the compiler as a
   dynamic-PIE ELF. It binds each `rattle_shim_*` through the GOT, and finds the library through
   `DT_RUNPATH $ORIGIN`.

Measured on 8 Neoverse-V2 cores with 30 GiB, from the 0.1.24 x86-64 archive (2026-12-22):

| Stage | Compiler | MIR | Facade | Link | Total |
|---|---|---|---|---|---|
| 1, over 0.1.24's library | 0.1.24 under qemu | 366 s | 768 s | 64 s | 20 min |
| 2, this checkout | stage 1, native | 230 s | 775 s | 969 s | 33 min |

Once the compiler exists, `danger fast` (Rattle's ARM64 back end) and `danger build` (`rattle mir`,
mir-llvm, `clang-19 -O3` and lld) find it in `build/aarch64/` with no settings, and both build for
the host by default. The compiler is a dev build that no theorem covers. Proofs still need x86-64.

The rest of this page describes the mir-llvm route for the compiler itself, which an x86-64 host
drives, or an AArch64 host under `RUN_UNDER=qemu-x86_64-static` for the MIR-writing steps.

## The mir-llvm route

It builds `rattle` for `aarch64-unknown-linux-gnu` through mir-llvm: the route user programs
already take to AArch64. `rattle mir` writes each crate's MIR. `tools/mir-llvm` turns the whole
program's MIR into LLVM IR, and `clang-19 --target=aarch64` compiles it. No new back end is
needed. `danger`, `danger-rt` and mir-llvm are Rust crates, which cargo already builds for
AArch64 (`scripts/release.sh`). Only the compiler takes the new route.

## Built: the mir-llvm route too

The 0.1.27 release's `danger-rattle-0.1.27-aarch64-unknown-linux-gnu.tar.gz` came out of this
route, on an AArch64 machine: the released 0.1.26 x86-64 compiler wrote the MIR under
`RUN_UNDER=qemu-x86_64-static`, and [scripts/aarch64-rattle.sh](../scripts/aarch64-rattle.sh)
drove mir-llvm, clang-19 and lld natively. Three build-tool fixes keep the route reproducible;
they are on `main`:

- `tools/mir-llvm/shard-ll.py` doubled `external` on the one global whose linkage is already
  external, so every non-zero shard failed to compile.
- `bootstrap/for-musl.sh` forced host-side rustc jobs onto `x86_64-unknown-linux-musl`; it picks
  the host's own musl triple now.
- `bootstrap/image/main.rs` compiles `memory.rs`, which rewrites musl's `memcpy` family with
  x86-64 SIMD, on x86_64 only; an AArch64 image keeps musl's own aarch64 implementations.

[scripts/aarch64-smoke.sh](../scripts/aarch64-smoke.sh) is the smoke test. `scripts/release.sh`
puts the result into the AArch64 archive.

## How the x86-64 compiler is linked

The bootstrap (`rattle/bootstrap/steps.sh` in the fork) links the compiler from two halves:

1. **The Rattle half.** Each crate below `compiler/cli/rattle`, including the standard library's,
   gets its interface, codegen interface and object. Then:
   - `rattle shims` on `compiler/antt` writes `antt.shims`. It is Rust: one `extern "C"` function,
     `rattle_shim_<escaped path>_<hash>`, for each of the 141 functions in
     `compiler/antt/src/facade.rt`'s `unsafe extern "Rust"` block.
   - `rattle imports` writes `rattle.imports`, an object that holds `main` and the shims' table.
2. **The image.** `bootstrap/image` is a Cargo package: antt, `compiler/antt-facade`, the shims,
   an allocator and musl. Cargo builds it for `x86_64-unknown-linux-musl` as a `#![no_main]`
   binary that links `rattle.imports` verbatim.

`rattle link --image` then joins the Rattle objects to the image. Rattle's calling convention
reaches the shims through the adapters in `compiler/backend/abi/ffi/adapters`. That convention
is x86-64's: `rax` to `r9` for results of up to 56 bytes, and `r11` for a large result's address.

## The AArch64 route

1. **The Rattle half, as MIR.** For each crate below `compiler/cli/rattle`, in the bootstrap's
   order, run `rattle interface`, `rattle codegen-interface` and `rattle mir`, with the x86-64
   compiler. MIR does not depend on the target: compile.sh already builds AArch64 programs from
   the same library MIR. Run `rattle shims` on `compiler/antt` as the bootstrap does.
2. **Emit the compiler.** Run `mir-llvm emit --crate rattle --target aarch64 --hosted --shims
   antt.shims` over every crate's MIR. Then `clang-19 --target=aarch64-unknown-linux-gnu -fPIC -c`
   the IR, and the new hosted runtime beside it. `ld.lld -r` joins both objects into one
   relocatable object, named `rattle.imports`.
3. **The image, for AArch64.** Lay out `bootstrap/image` as `lay_out_image` does, with the shims
   and that object. Then `cargo rustc --target aarch64-unknown-linux-musl --bin image`, with the
   bootstrap's `RUSTFLAGS` and `for-musl.sh`. `main.rs` is unchanged: it links
   `rattle.imports` verbatim, and now that object holds the whole compiler.

The result is a static `aarch64-unknown-linux-musl` executable. It runs on any AArch64 Linux, as
the archive's name, `aarch64-unknown-linux-gnu`, promises.

## What the mir-llvm emit needed

Reading the fork's earlier state found these five. Items 1 and 2 shipped before 0.1.27: the
released build emitted the whole compiler with `--hosted --shims` and no stubs, and the shipped
compiler runs programs with foreign calls. Item 3 is partially mapped: several calls still have
no AArch64 number, and the emit refuses any of them the compiler then reaches. Items 4 and 5
stand.

1. **Foreign calls.** A call to a function with no MIR becomes a stub that calls
   `rattle_unsupported`: `stub_text` in `src/emit.rs`. mir-llvm decodes each unit's `foreign`
   names (`decode.rs`) and never uses them. With `--shims FILE`, a call to an `extern "Rust"`
   function should become a C call to its shim:
   - Find the shim by the `rattle_shim_<escaped path>_` prefix in `antt.shims`.
     `foreign/src/shims.rt`, `escaped`, gives the escaping: every byte that is not alphanumeric
     becomes `_` and its two hex digits. Reading the hash from that file avoids recomputing the
     compiler's `ItemId` hash.
   - Lower the arguments as `from_c` in `shims.rt` lays them out:
     - a primitive, by value;
     - a reference, or an `InPlace` value, as a pointer;
     - a slice or a `str`, as two arguments, the pointer and the length;
     - an owned opaque value, as a `Box` pointer.
   - Lower the result as `to_c` does:
     - a primitive, or a pointer to one;
     - a `Box` pointer;
     - `Slice`, `{ ptr, i64 }`, returned by value. AAPCS64 returns it in `x0` and `x1`, and LLVM
       lowers a `{ ptr, i64 }` return the same way.
   - The adapters' x86-64 register plan is not needed: mir-llvm already calls in LLVM's C
     convention.
   - Whatever else `rattle imports` puts in its table, such as a drop for an opaque type, has to
     be emitted the same way. Read `compiler/backend/abi/ffi/foreign` before implementing this.
2. **A hosted runtime.** `runtime/runtime.c` is freestanding. It owns `_start`, `memcpy`, `memset`,
   `memmove`, `memcmp`, `bcmp` and `roundeven`, and it keeps each thread's Rattle locals in
   `tpidr_el0`. In the image, musl owns all of these, and `tpidr_el0` is musl's thread pointer.
   With `--hosted`, the program links `runtime/hosted.c` instead, which:
   - defines `main(argc, argv, envp)`. It fills `rattle_input_bounds` from `argv` and `envp` as
     `rattle_start` does, calls `rattle_main_function`, and returns its status, so that libc's
     `exit` runs. `rattle imports`' `main` shows what else it must do before it returns.
   - implements `rattle_thread_locals` with a `__thread` pointer to a block of
     `rattle_thread_local_size` bytes. It allocates the block on a thread's first call.
   - implements `rattle_spawn` with `pthread_create`. Each Rattle thread is a pthread, as in Rattle's
     hosted runtime (`ffi/README.md`).
   - keeps `rattle_system_call`, `rattle_map_pages`, `rattle_wait` and `rattle_wake` as
     runtime.c has them. They are raw system calls, which return `-errno` as Rattle expects.
   - leaves out `runtime/musl/*.c` and `runtime/compiler-rt/*.c`. musl and Rust's
     `compiler_builtins` define the same symbols, including AArch64's outline atomics.
3. **System calls with no AArch64 number.** `src/system_calls.rs` gives 28 calls no AArch64
   number. They are `open`, `stat`, `lstat`, `access`, `readlink`, `getdents`, `rename`,
   `unlink`, `mkdir`, `rmdir`, `link`, `symlink`, `mknod`, `chmod`, `chown`, `lchown`, `utime`,
   `utimes`, `futimesat`, `pipe`, `dup2`, `eventfd`, `epoll_create`, `epoll_wait`,
   `inotify_init`, `time`, `getpgrp`, `poll` and `select`.
   - A reachable one fails the emit with "NAME on this target". For example, `std::fs`'s
     ownership functions call `chown` and `lchown`.
   - On AArch64, mir-llvm should rewrite each one to the `*at` or `2` call that Linux's generic
     table has. For example, `chown(p, u, g)` becomes `fchownat(AT_FDCWD, p, u, g, 0)`.
   - `getdents` (its record layout differs from `getdents64`'s), `time`, `poll`, `select` and the
     `utime` family need more than a renumbering. Rewrite only those the compiler reaches. The
     emit names them.
4. **The `targets` attribute.** Nine crates of the compiler's driver and CLI say
   `#![targets("x86_64-linux")]`, and `compiler/antt` does too. The resolver's `BuildTarget` has
   only `X64Linux`. MIR is written on the x86-64 host, so the attribute does not stop step 1.
   No Rattle source in the compiler or the library tests `target_arch`.
   - An AArch64 `rattle` that reads these crates again, as a bootstrap on AArch64 would, needs an
     `Aarch64Linux` target there.
   - A user's crate on AArch64 says no `targets`, so the AArch64 toolchain does not need it.
5. **antt, as Rust.** antt builds for AArch64 already:
   - its two `target_arch = "x86_64"` uses have fallbacks: `antt/kernels/judge/src/raw.rs`'s
     prefetch, and the SHA-NI path in `antt/third_party/sha2/crates/antt-appendvec/src/sha_ni.rs`;
   - `bootstrap/for-musl.sh` adds the host's own musl target only to a rustc invocation that has
     none;
   - the toolchain needs `rustup target add aarch64-unknown-linux-musl`.

There is no `asm fn` in the compiler or the library outside tests, so there is no machine code
to port.

## What the AArch64 toolchain does

It does, as the 0.1.27 archive shows:
- `danger check` fails `peterson.dg` with the variant `bug` and passes it without, and
  `rattle mir --danger-model` writes a model's MIR natively. That is how the packaged toolchain
  prebuilds and re-verifies its standard library.
- `danger build --backend llvm` builds and runs for the machine itself.
- `danger build --backend rattle` and `--backend rattle-o3` also build and run for `--target
  aarch64`: the fork's own back ends emit AArch64 too.

It does not:
- **Verdicts.** The AArch64 archive has no proof kits. A kit pins the compiler that Bazel's
  library proofs ran with, which is the bootstrap's x86-64 `rattle`. An AArch64 `rattle` is a
  different executable of the same sources, compiled by mir-llvm and LLVM rather than by Rattle's
  back end. Whether such a compiler may check verdicts is a decision. So is whether a verdict
  proved against Rattle's x86-64 machine covers AArch64's weaker memory model.
  [publishing.md](publishing.md) lists both.

## Checks

`scripts/aarch64-smoke.sh ARCHIVE` unpacks the AArch64 archive and runs it under `qemu-aarch64`
on an x86-64 host. It checks that:
1. `rattle --help` runs and names `--danger-model` and `--explore`.
2. The AArch64 `rattle mir` writes byte for byte the MIR that the x86-64 `rattle` writes for
   `examples/peterson.dg`'s model, and for `bench/word_frequency.rs`. This is a differential
   check of the whole compiler.
3. `danger-fork check` finds `mutual_exclusion` violated in `peterson.dg` with the variant `bug`,
   and reaches INCOMPLETE without it. A bounded search never passes.
4. `danger-fork build` and `danger build --backend llvm` build `peterson.dg`, and the build runs
   and exits 0.
5. `danger check` fails `peterson.dg` with the variant `bug` and passes it without. That uses the
   host's cargo, so it checks the AArch64 `danger` and leaves the runtime to step 4.

The same script runs natively on an AArch64 machine, without qemu.
## The shipped artifact's verdict story (decided)

The 0.1.27 CLI archive's AArch64 `bin/rattle` was built through the mir-llvm route on this
very count, and the released toolchain archive carries the same compiler. What stands from
`0.1.27` on:

- `danger check --explorer mir` (or `danger-fork check`) lowers the `.dg` and explores on the
  AArch64 host natively; the MIR is recorded byte for byte against the x86-64 kit compiler's
  by [aarch64-verdicts.sh](../scripts/aarch64-verdicts.sh), and the checker being a pure
  function of the MIR and the knobs (FormalInduction.antt's chain mod) gives the
  transport. [publishing.md](publishing.md) names the sound-interim caveats.
- The proof kits keep the x86-64 kit compiler because Bazel's library proofs ran there; the
  AArch64 compiler is checked against that kit's own MIR, byte for byte, per model.

