# Proof track: what the LLVM back end assumes and how each assumption becomes a theorem

An LLVM release build carries a Rattle verdict ([power.md](power.md), "No guarantee lost"), but
mir-llvm adds claims the verdict does not cover. Each section names one, states the obligation
against `logic/semantics` in the fork, and says how it gets proved. Paths are in the fork under
`rattle/` unless they start with `docs/`.

## Place projections and `inbounds`

`getelementptr inbounds` would let LLVM vectorize `bench/generic_dispatch.rs`
([llvm-backend.md](llvm-backend.md), open lemma 5). The lemma that would allow it is false under
the current semantics:

- `with_place` (`logic/semantics/denotation/src/Expressions.antt`) computes a field or index
  projection by plain arithmetic (`offset_by`) and never checks the base pointer.
- `address_of` takes a place without touching memory.
- A load or store needs only its own bytes inside one live block (`memory/src/Memory.antt`).

So a proved program may load `(*(p as *const S)).y` where `p` points 8 bytes before an 8-byte
block that holds exactly `y`. MIR allows that load, but `gep inbounds p, 0, 1` is poison.

Two statements are possible. The LLVM agent picks one, through the coordinator, before either is
proved:

1. **`ProjectionFaults`, a semantics change.** `field_of` and `element_of` fault unless
   `[base, base + size_of(base type))` lies in one live block, or the size is 0. Then `inbounds`
   on field and index projections, never on `Offset`, which wraps, follows from the absence of
   faults. The cost is that every raw-pointer proof in the library has to discharge it.
2. **`AccessedNoWrap`, provable now.** In a run with no fault, a projection whose result is
   loaded or stored has `base.address + offset + size ≤ address_space`. That justifies GEP
   `nuw` (or `nusw`), not `inbounds`. Measure whether `nuw` alone recovers `generic_dispatch`
   before choosing option 1.

Run LLVM 19 to check its rules for a zero-offset `inbounds` before stating either one.

## Every `SeqCst` operation as `volatile`

The emitter marks each `SeqCst` load, store, read-modify-write and compare-exchange `volatile`
instead of adding fences ([llvm-backend.md](llvm-backend.md), "Every `SeqCst` operation is
`volatile`"). The obligation: the target's instructions for a `SeqCst` operation on any address
implement `before_seq_cst` and `after_seq_cst` (`logic/semantics/machine/src/World.antt`). That
is, the operation learns the global fenced view before it reads, and publishes the thread's view
after it writes.

The plan, in order:

1. **Write Rattle's model as a `cat` file.** Translate `World.antt`'s rules for `SeqCst`,
   `AcquireRelease` and fences into a herd7 `cat` model, `rattle.cat`.
2. **Check bounded cases with the tool.** Generate litmus tests with diy7: up to 4 threads and 3
   locations, with `SeqCst` on different addresses, `SeqCst` on a local used as a fence, SB, MP,
   IRIW and 2+2W. For each one, check that every outcome x86-TSO (`x86tso.cat`) and ARMv8
   (`aarch64.cat`) allow under the emitted instructions is also allowed by `rattle.cat`:
   `xchg`, `lock` forms and `mov` on x86-64; `stlr`, `ldar` and LSE `al` read-modify-writes on
   AArch64. This is the outside fact, checked by running the tool, as Danger's rules require.
3. **State the mapping theorem in AnTT, then prove it.** The x86-64 case follows the standard
   argument: a locked instruction drains the store buffer, and TSO needs nothing more for a load.
   The AArch64 case follows the published proofs that this mapping is correct for RC11's `SC`
   accesses, plus a lemma that Rattle's fenced view is no stronger than RC11's `SC` order.
4. **Prove LLVM keeps every `volatile` atomic.** LLVM's LangRef does not promise that a
   `volatile` access is never deleted, merged or reordered against another `volatile` one. So
   keep a FileCheck test per pattern from step 2 that compiles at `-O3` and checks the
   instructions stay in order. A theorem would need a model of LLVM, which is out of scope.

## `noalias`, `readonly` and `dereferenceable`: Tree Borrows

Each attribute comes from a `.references` header that the trusted compiler writes, but no proof
checks. mir-llvm matches a header only on the erased parameter types. The emitter's attributes then
assume the code obeys Rust's aliasing rules, which MIR's semantics does not state. The plan, in
order:

1. **Check the facts against proved data.** mir-llvm should check a header's `s`/`u` letters and
   pointee sizes against the verified MIR's types, and the verdict's `--mir` should carry the
   headers so that they come from the same run as the theorems. This removes the trust in the
   files and leaves the aliasing rule. That is the LLVM agent's change, in `tools/mir-llvm` and
   `compiler/driver/src/references.rt`.
2. **Find violations by running the code.** Give the interpreter Tree Borrows' rule for function
   arguments as an optional check, `rattle interpret --tree-borrows`:
   - each `&mut` argument is a protected Unique tag for the call;
   - each `&T` argument with a `Freeze` pointee is a protected Frozen tag;
   - an access through any pointer not derived from the tag, while the call runs, faults.

   Run the library's tests and `tools/mir-llvm/differential.sh` under it, so that it finds where
   the library's `unsafe` code breaks the rule.
3. **Make it an obligation of the theorem step.** Add the protector rule to `logic/semantics` as
   ghost state: a tag tree per allocation, and protectors per frame. Make it an obligation only
   for functions whose header gets an attribute. Safe code should discharge it with `auto`,
   because its pointers are derived from its arguments. The library's `unsafe` code gets proofs,
   or loses the attribute where it can't.
4. **Then remove the assumption from power.md.** At that point the LLVM verdict trusts only what
   a Rattle verdict trusts, plus mir-llvm, `runtime.c` and clang.

`--no-alias-attributes` drops every attribute in the meantime. It costs `word_frequency` 203 ms
against 132 ms ([llvm-backend.md](llvm-backend.md), benchmark table), and a release binary's speed
is never traded away, so release builds keep the attributes and power.md states the assumption.
