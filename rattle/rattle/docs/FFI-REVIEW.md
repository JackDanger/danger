# Apple Silicon static libraries and the foreign-call boundary

The [standalone builder](../tools/rattle-mac/library.sh) produces one arm64
archive for use in a native **executable**. The Mach-O startup path relies on
`__mh_execute_header`. Dynamic loading and unloading are outside this interface.

## Try a C caller

From the inner `rattle/` directory on Apple Silicon, use the native compiler,
Xcode tools, Python 3 and rustc 1.82 or newer. The build uses rustc for the
builder. The resulting C executable needs no Rust toolchain to run.

```sh
tools/rattle-mac/library.sh kit tools/cargo/tests/boundary/rattle/kit/src/lib.rt kit-output
clang -arch arm64 -Ikit-output tools/rattle-mac/library/count.c \
  kit-output/librattle_build_objects.a -o kit-output/count
kit-output/count 'one two  three'
```

The [example](../tools/rattle-mac/library/count.c) prints 3. It initializes
the runtime before passing a borrowed byte slice as a pointer and length.
The [Rust example](../tests/rattle-mac/library/consumer.rs) uses the generated
wrappers and explicitly marks the foreign calls unsafe.

## Checks you can repeat

Run [tests/rattle-mac/library/check.sh](../tests/rattle-mac/library/check.sh).
It uses a fresh output path containing a space. It compares expected values in
separate C and Rust processes linked to the same archive.

| Check | What the test establishes |
| --- | --- |
| ARM64 slice and linking | lipo accepts the archive and both native executables start. |
| Arguments, threads and data | Both callers see their argument count, run a Rattle worker, pass a structure by value and check a slice write with surrounding bytes. Two C callers can enter initialization concurrently. |
| Reserved names | A fixture that exports `rattle_library_init` is rejected before publication. Before this check, nm reported two definitions in one archive. The selected definition could bypass startup. |
| Existing directory | The wrapper refuses to reuse it. |
| Unproved Rust API | rustc must reject calling `kit_count` outside an unsafe block with E0133. |
| Startup failure | Test doubles for thread creation and the runtime entry point exercise EAGAIN and EIO. Repeated calls return the same failure and make one attempt. |
| C example | Repeated spaces and an empty slice produce the expected counts. |

## What remains trusted

The standalone build is unproved. The optional [Cargo proof check](../tools/cargo/README.md)
concerns MIR contracts for the requested crates. These tests provide no formal
guarantee about generated machine code, symbol rewriting, relocation, the
linker, the Darwin runtime, the generated Rust wrappers or the foreign host.

- The caller must declare the exact ABI and keep borrowed memory valid and
  aligned. Mutable arguments need exclusive access. The compiler cannot infer
  ownership, pointer validity, callback lifetimes or host synchronization from
  a symbol table. The tests avoid deliberately invalid pointers and data races.
- The process must contain one runtime owner. Link the archive normally.
  The C startup member and Rust startup wrappers both supply a parking
  callback. Do not force-load all members or override runtime symbols.
- The C startup API waits until the runtime parks on a detached thread. A
  returned entry point is a failure even when it returns zero. There is no
  timeout for a stuck startup routine. C initialization defers cancellation
  during the condition wait to protect its mutex. The tests do not establish
  cancellation safety, scheduler fairness or deadlock freedom.
- Do not mutate argv or the environment during startup, cancel the parked
  thread, or resume the runtime after a fork. Never unwind across the ABI.
  A trap, panic or process exit may terminate the host. Keep buffered output
  on the host side when it must be flushed before exit.
- `library.sh --dynamic --catch-panics` is the one exception to "never unwind
  across the ABI". Its panic routine restores the registers of the outermost
  foreign caller and returns there. It resumes no Rattle frame and refuses to
  enter the library again. It ends the process instead if the call entered
  Rattle twice or came from a thread that Rattle started. `catch.c` gives the
  reasons to think that this is sound, and `catch.c` in the tests exercises
  them. No theorem covers it: the proofs assume that a panic never returns.
