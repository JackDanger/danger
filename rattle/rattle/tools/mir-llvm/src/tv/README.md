# Per-function translation validation

`danger build --release --verify-codegen` produces a native library object.
Validation checks for a defined return at the target ABI and the same final
value at every memory address, for all inputs in the contract domain and all
permitted initial byte memories. No validation code is linked into the object.

## Run it

Build the two Rust binaries separately. `mir-llvm` has its own Cargo workspace.

```sh
cargo build --locked --release --bin danger
cargo build --locked --release --manifest-path rattle/antt/Cargo.toml -p antt --bin antt
cargo build --locked --release --manifest-path rattle/rattle/tools/mir-llvm/Cargo.toml
export DANGER_HOME="$PWD"
export DANGER="$PWD/target/release/danger"
export MIR_LLVM="$PWD/rattle/rattle/tools/mir-llvm/target/release/mir-llvm"
export LLVM_BIN="$(llvm-config --bindir)"
export ANTT_HOME="$PWD/rattle/antt"
export ANTT="$ANTT_HOME/target/release/antt"
export DANGER_Z3="$(command -v z3)"

"$DANGER" build kernels.rs --release --verify-codegen --backend llvm --lib -o kernels.o
"$MIR_LLVM" replay-codegen kernels.o
```

Use a local Rattle toolchain with library sources. Set `DANGER_TOOLCHAIN` if
needed and unset `DANGER_BUILD_HOST`. Use the Z3 version required by Danger's
contract checker. `LLVM_BIN` should contain matching versions of `opt`, `llc`
and `llvm-objdump`. Relative paths in `LLVM_BIN` start at the directory
where you run the command. When a distribution includes both
`toolchain/mir-llvm/target/release/mir-llvm` and the sibling
`toolchain/antt/` checker and library, the backend finds the pair after
relocation. Explicit `ANTT_HOME` and `ANTT` settings take precedence.
On Apple silicon the driver asks clang for the Darwin
target and layout. Linux targets are `--target aarch64` and `--target x86_64`.
`DANGER_TV_TRACE=1` prints solver decisions and timings. The backend runs
Z3 queries and AnTT checks concurrently for both MIR and standalone LLVM.
A machine with at least six available CPUs defaults to three Z3 workers
and three AnTT workers. With fewer CPUs, Z3 uses up to four available
CPUs and AnTT uses two workers.

Set `DANGER_TV_JOBS` for Z3 and `DANGER_TV_ANTT_JOBS` for AnTT. Both accept
1 through 128. If you set only one limit, the other pool keeps its original
default of up to four for Z3 or two for AnTT. For a busy machine or several
concurrent builds, try setting both to one. AnTT checks the same proof files
at every setting. Adding workers can increase peak memory.

A small input for `kernels.rs` follows.

```rust
#[requires(x < 200)]
#[ensures(|r| r == x + 1)]
pub fn next_byte(x: u8) -> u8 { x + 1 }

#[ensures(|r| r <= 255)]
pub fn low_byte(x: u32) -> u32 { x & 255 }
```

The CLI requires a nonvacuous SMT proof for every function before lowering
the checked bodies. It supports conjunctions of Boolean guards, comparisons
on integer arguments and byte-slice lengths, and integer ranges with either
operand order. A missing endpoint comes from the integer type. A mask such
as `(x & (x - 1)) == 0` on an unsigned word needs a separate guard like
`x != 0` before the compiler can use a power-of-two fact. For public functions
with unverified callers, parameter-only facts restrict the validation domain
without authorizing trap elision or inserting `llvm.assume`. Callers must
satisfy the export contracts. A byte slice crosses the boundary as a pointer
and a 64-bit length. Shared slices may alias. Mutable slices require exclusive
access.

Put functions destined for the same binary in one source file for this
mode. Each hosted object defines the runtime symbol `rattle_thread_local_size`.
Linking two such objects together can cause a duplicate definition.

For existing MIR, supply the dependency MIR files as positional parameters in
build order. For Darwin, provide the compiler's target triple and data layout.

```sh
"$MIR_LLVM" emit --crate kernels --lib --hosted --target x86_64 \
    --proof-facts kernels.rs.pfacts --verify-codegen --output kernels.o \
    "$@" kernels.rtm
```

Standalone verification starts at the supplied MIR. Both proof fact formats
select their named functions. Omitting all fact files selects the concrete
crate functions. To restrict validation to particular exports, repeat
`--verify-codegen-fn NAME`. Each name must match a distinct function exactly,
either as `NAME` or `CRATE::NAME`. Replay preserves that selection. A selected
function with no parameter facts is checked on its whole type domain. An
empty selection is an error. Callers must establish any parameter premises.

In format 2 each target needs a `bind NAME mir_sha256 DIGEST` line in the
same file, including targets with only a TV comparison. The digest is the
SHA-256 of the decoded and repacked MIR function, recorded as `mir` in its
receipt. A digest mismatch or mixed formats for one target stop validation.
The TV path accepts format 1 summaries as claims for a fresh validation.
It resolves each name to one exact crate function, pins the proposed lowering
to that function's digest in memory, and rechecks the translation before
publication. This does not enable format 1 on ordinary builds. The original
input bytes are kept for replay in both cases.

For example, a function with `bytes: &[u8], i: usize` and
`#[requires(i < bytes.len())]` has this extra TV premise.

```text
format 1
tv_compare checked_byte arg1 < len0
```

Indices count source arguments starting at zero, before expansion to ABI
words. Use `argN` for an integer and `lenN` for a slice length. Both operands
must agree in width and signedness. Compare either kind of operand to a
decimal constant in its own type, for example `len0 > const0` or
`arg1 != const-1`. Values must fit before conversion. Each line adds a required
clause. One clause may have up to 64 comparisons joined by `||`. For example,
the following declaration allows negative divisors, including `-1` whenever
the quotient fits.

```rust
#[requires(y != 0 && (x != -2147483648 || y != -1))]
#[ensures(|r| r == x / y)]
pub fn quotient(x: i32, y: i32) -> i32 { x / y }
```

Its validation domain has two clauses.

```text
format 1
param_nonzero quotient 1
tv_compare quotient arg0 != const-2147483648 || arg1 != const-1
```

Use parentheses around alternatives within a conjunction. The CLI refuses
mixed operators at one level and conjunctions nested in alternatives.
The full disjunction is a validation premise. Individual alternatives
cannot authorize an optimization or restrict the other alternatives.

For related arguments Z3 proposes a joint assignment. The validator accepts only
width-checked words and AnTT evaluates the original predicate on those words.
The receipt records each ABI argument in order as an unsigned decimal word.
Replay checks the saved sample against the rebuilt predicate, so a solver
that chooses a different model cannot change the proof.

Return ranges, no-overflow claims, trap exclusions and LLVM assumptions must
survive the comparisons. A source sidecar supplies no contract proof. Use
the Danger CLI to include source contract checking.

## Verified whole-program input

To validate selected functions from a `rattle verdict --mir` program, use
the digest recorded by its producer. This mode takes the crate name from
the program's main entry, preserves the verdict's list of proved pointer
steps and permits reference headers. It refuses additional MIR bodies,
explicit crate selection and hosted code.

```sh
"$MIR_LLVM" emit --verify-codegen --verified program.mir --sha256 "$VERDICT_SHA256" \
    --references app.rtm.references --proof-facts app.pfacts --target x86_64 \
    --output app-kernels.o
"$MIR_LLVM" replay-codegen app-kernels.o
```

The output contains the selected exports of the main crate. The entry
point and other unselected code receive no translation claim. Keep the
producer's authenticated digest separately. The internal checksum and the
archived digest detect changes to a program during validation and replay.
They cannot establish the provenance of a new file on their own.

## Standalone LLVM input

Use this mode for a scalar IR reproducer when MIR is unavailable.

```sh
"$MIR_LLVM" verify-codegen example.ll --target x86_64 --fn example
```

The input must use the supported LLVM syntax and integer ABI. With no target
directive, the default is Linux AArch64. The command accepts only exact
function names and format 1 scalar premise files. A format 2 binding needs
the original MIR and the `emit` command. Selected private definitions are
made visible in the copy sent to LLVM. The summary records the digests of
both the original file and the actual optimizer input.

`example.ll.tvcert.json` identifies the two comparisons with the scope
`llvm-to-object`. Its adjacent `.tv/` directory holds `.ircert` files, solver
inputs, AnTT evidence and code. Repeat the standalone command with the
same arguments to rebuild and compare the entire result. Both translation
steps must pass Z3 and AnTT for every selected function before the backend
publishes the summary. A worker failure leaves the previous output intact.
This mode cannot establish a MIR proof. A `.ll` primary output of `emit --verify-codegen`
also has a JSON summary. Its scope is `mir-to-object` and the per-function
files have the extension `.tvcert`. Check the receipts and all of the inputs
during replay. The legacy JSON `overall_digest` covers only the code
digests, names and two backend statuses.

## Evidence and replay

Keep `kernels.o.tv/` beside `kernels.o`. The standalone `emit` command also
accepts a primary `.ll` output, with the native object in the bundle.

| Path inside the bundle | Contents |
| --- | --- |
| `inputs.tv`, `inputs/` | Target, MIR, sidecars, facts and input hashes |
| `input.ll`, `optimized.ll` | Raw LLVM input and actual `opt -O3 -S` output |
| `code.o`, `code.asm` | `llc -O3 -filetype=obj` output and disassembly with relocations |
| `*.tvcert` | Function identity, ABI, contract, artifact hashes, ordered obligations and theorem instance |
| `queries/*.smt2` | Exact satisfiability and counterexample queries |
| `src/Native*.antt` | Domain witnesses and individual refutations |
| `src/Control*.antt` | Shared vector queries and proofs, named by the SHA-256 of their source |
| `src/TranslationValidation.antt`, `src/Instances.antt`, `src/Lib.antt` | Composition theorem, typed applications and module list |

A private staging directory holds pending files. The backend records hashes
of the buffers that generated the obligations. After both checkers finish
it checks every staged file against that list and publishes the checked
object bytes. The driver checks a fresh
completion report against the installed object and all receipt hashes.
This detects a silent backend even if a previous build left valid files.
An unknown or malformed answer, timeout, unsupported instruction, incomplete verdict, hole or rejected
declaration prevents publication. Existing outputs must match byte for byte.
Choose a fresh name to build changed code. Replay regenerates the evidence from
the captured MIR, repeats both checkers and compares every file, including
the installed object. Use the same compiler and LLVM versions. For distribution,
authenticate the expected object and inputs separately. Hashes identify bytes
and do not authenticate a publisher.

## Proof boundary

* Scalar validation evaluates MIR, raw IR, optimized IR and the disassembled
  machine function independently. Each comparison checks path coverage and
  disjointness, definedness, return value and memory. `nsw`, `nuw`, signed
  division, shifts and half-open LLVM ranges use the declared word widths.
  The validator checks [range metadata](https://llvm.org/docs/LangRef.html#range-metadata)
  on integer loads and calls as a union of up to 64 half-open intervals.
  The intervals can wrap through zero. SMT checks the endpoints directly.
  AnTT compares the value and upper endpoint after subtracting the lower
  endpoint modulo the word size. The theorem `range_exact` proves the two
  tests agree for any modulus and all bounded operands. Poison is tracked per lane.
  A select may mask an unused poison lane. A [load with `!noundef`](https://llvm.org/docs/LangRef.html#load-instruction)
  must produce only defined lanes, even when the entire result is unused.
  The SMT translation of [LLVM population count](https://llvm.org/docs/LangRef.html#llvm-ctpop-intrinsic)
  sums the individual bits. AnTT counts low bits by recursion and checks
  the one-bit result for a nonzero input satisfying the mask by induction.
  Poison at a required defined use fails. The four-lane integer reduction
  checks every lane, including any remaining poison after a lane insertion.
* Scalar [absolute value](https://llvm.org/docs/LangRef.html#llvm-abs-intrinsic)
  respects the signed minimum poison flag. A
  [funnel shift](https://llvm.org/docs/LangRef.html#llvm-fshl-intrinsic)
  reads both words, even when the count reduces to zero.
  [Byte reversal](https://llvm.org/docs/LangRef.html#llvm-bswap-intrinsic)
  and unsigned [saturating arithmetic](https://llvm.org/docs/LangRef.html#llvm-usub-sat-intrinsics)
  have separate word and machine checks. For packed words, the AnTT
  encoder can use addition only when the operands have disjoint possible
  one bits. It derives the masks from constants and operations. The
  `packed_or` theorem establishes the rule under those mask bounds.
* For the signed and unsigned [LLVM overflow intrinsics](https://llvm.org/docs/LangRef.html#arithmetic-with-overflow-intrinsics),
  both the low result and overflow bit are defined on overflow. The
  validator checks add, subtract and multiply on 8-, 16-, 32- and 64-bit
  words. AnTT proves `product_low_eq` for operands widened before a
  multiply. A high-half read retains its shift. The machine checks include
  [IMUL](https://www.felixcloutier.com/x86/imul) and its defined CF and OF
  flags, [SMULH](https://www.scs.stanford.edu/~zyedidia/arm64/smulh.html)
  and the exact signedness and width of an
  [extended comparison](https://www.scs.stanford.edu/~zyedidia/arm64/cmp_subs_addsub_ext.html).
* Each [assumption bundle](https://llvm.org/docs/LangRef.html#assume-operand-bundles)
  for `noundef`, `nonnull`, alignment or dereferenceability must hold at the
  call. This includes the optional alignment offset and dynamic byte counts.
  Unsupported guarantees such as `separate_storage` fail validation. Distinct
  byte ranges can share an allocation. [GEP](https://llvm.org/docs/LangRef.html#getelementptr-instruction)
  sign-extends the index before scaling and checks every supported nowrap
  promise. Supported strides include scalar words and power-of-two byte arrays.
  Accesses must stay in the original borrow even if another starts at its end.
  When a vector loop computes addresses with `or disjoint`, `cursor_fault`
  checks the low bits and the distance to address zero. AnTT proves both
  directions of the equivalence to checking every lane from 1 through
  `2^k - 1`. The matcher requires the same base and cursor throughout
  and every offset exactly once. Offset zero has its own obligation.
* For a single byte store, Z3 compares entire arrays. The AnTT theorem
  `byte_store_exact` proves that a store can disappear precisely when
  the written byte already had its new value. For one store on each side,
  `paired_store_exact` proves equality when the addresses and bytes
  match or both writes preserve their original bytes. This reduction
  requires a common initial heap. `update_congruent` covers successive
  identical updates, including repeated writes to the same address.
  A byte mismatch at any address refutes the stronger heap refinement
  even if the return values agree. The `scalar_refinement` theorem
  derives the scalar relation by forgetting the final heap.
* A helper can read through an explicit pointer parameter with the
  required permissions. For a void helper returning a tuple through a
  private first argument, only that one stack allocation can be updated.
  Each returning path carries its own integer fields and padding. A helper
  cannot end its caller's allocation lifetime or return a pointer in the
  slot, even via a copy. Loading a pointer stored inside a caller's
  stack cell gives no permission to follow it to another allocation,
  including through a local copy or nested call. This conservatively
  enforces the [LLVM argument memory restriction](https://llvm.org/docs/LangRef.html#fnattr-memory).
* The validator checks nonvolatile, constant-size
  [LLVM memory transfers](https://llvm.org/docs/LangRef.html#llvm-memcpy-intrinsic)
  between byte slices up to 16 bytes, including alignment, both bounds
  and access permissions. A nonempty copy requires disjoint regions.
  A [move](https://llvm.org/docs/LangRef.html#llvm-memmove-intrinsic)
  takes a snapshot before updating overlapping bytes. A zero-length
  transfer preserves memory and still checks argument attributes.
* The IR lifter checks integer argument and result extensions at definitions
  and calls. Darwin ARM64 requires extension through bit 31 for narrow
  arguments and results. On Linux the caller reads the low return bits.
  The [LLVM x86 return convention](https://github.com/llvm/llvm-project/blob/release/19.x/llvm/lib/Target/X86/X86CallingConv.td#L220-L239)
  assigns byte and halfword results to AL and AX. A Boolean result fills AL.
  Both ELF entry points accept arbitrary excess bits in narrow arguments.
  In particular, a System V caller passing a 16-bit integer may leave
  bits 16 through 31 unspecified. The x86-64 validator catches a move from
  the entire 32-bit register in place of a required sign or zero extension.
  See the [AMD64 ABI parameter passing rules](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex)
  and the [Arm procedure call standard](https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst).
  Boolean arguments and results use LLVM i1 and require a complete
  byte encoding of 0 or 1 at the native interface. A partial x86-64 register
  write retains arbitrary upper bits until they are defined.
  The [Intel MOV encoding](https://cdrdv2-public.intel.com/782151/253667-sdm-vol-2b.pdf#page=37)
  distinguishes the legacy high bytes AH, CH and DH from the registers
  selected by a REX prefix. A high-byte write changes only bits 8 to 15.
* An ARM64 [load pair](https://www.scs.stanford.edu/~zyedidia/arm64/ldp_gen.html)
  needs distinct destination registers. A [store pair](https://www.scs.stanford.edu/~zyedidia/arm64/stp_gen.html)
  may read one register twice. Both check for writeback conflicts.
* Machine division checks the zero and overflow behavior of the target.
  The x86-64 dividend must have a high word equal to the sign or zero
  extension of the low word. For an ARM divide and multiply-subtract
  that compute a remainder, both checkers verify the quotient identity
  and the modular subtraction for both signs. The match requires the
  same dividend and divisor throughout.
* Unsigned division by a constant can use a wide multiply,
  [UMULH](https://www.scs.stanford.edu/~zyedidia/arm64/umulh.html)
  or [MUL](https://www.felixcloutier.com/x86/mul), and shifts.
  The validator recovers a candidate divisor from the actual multiplier.
  Z3 and AnTT check the proposed identity over the entire input word,
  including truncation, optional correction and both shifts.
  A valid reciprocal for the wrong divisor still fails the independent
  comparison with the optimized IR.
* The ABI model assumes a valid, private stack disjoint from live caller
  memory. It permits a matched AArch64 frame and link register save, one
  x86-64 volatile register push, or an aligned reservation of up to 128
  bytes. A local array of up to 16 bytes can be initialized from scalar
  operands and indexed symbolically. MIR addresses expire at the end of
  their storage scope. LLVM loads must select a live, initialized byte.
  On ARM64 the [byte store](https://www.scs.stanford.edu/~zyedidia/arm64/strb_imm.html)
  cannot overlap the saved frame record. A [register-offset byte load](https://www.scs.stanford.edu/~zyedidia/arm64/ldrb_reg.html)
  or x86-64 indexed load must address a byte initialized during the current
  reservation. An address derived from SP cannot pass as an integer.
  An outstanding save or reservation at a return or induction cutpoint
  fails validation.
* Bounded loops have a budget of 32 back edges. A small scalar range or a
  slice length bound may suggest a shorter expansion. This includes byte
  reductions and loops with early returns. A preliminary SMT check can trigger a retry
  at the full budget. Both cases require an independently proved
  exclusion for residual paths and branches reaching unsupported instructions.
  This also covers entry into a vectorized loop when the contract only
  permits the scalar tail. An input reaching one of those paths indicates
  incomplete validation. Longer supported slice loops use
  cutpoints to check entry, every iteration for an arbitrary cursor, live
  values, memory, exit and strict progress. Vector groups are checked against
  scalar byte steps, including the tail. For a covered simulation the AnTT
  proof uses induction on the number of bytes left to derive a finite,
  defined execution on both sides with identical return value and heap.
  A nondecreasing transition invalidates the induction argument.
* LLVM `monotonic` loads and stores require an exclusive mutable slice,
  in-bounds provenance and alignment. Shared or synchronizing atomics require
  a separate concurrency argument. The standalone validator admits a
  request for `atomic_order f monotonic` only for a closed MIR leaf
  with one exclusive byte slice, no other pointer input, no calls or
  globals, and only acquire loads or release stores of bytes as atomic
  operations. The checker verifies both provenance and the exclusive
  access requirement before comparing the loaded values and stores.
  Sequentially consistent, volatile and read-modify-write operations
  remain outside this rule. The caller must uphold the exclusive borrow
  for the entire call. This restriction gives the equal observations used
  by `atomic_weakening_sound` in `proofs/src/ContractElision.antt`.
* Z3 checks every query. AnTT independently reduces a concrete domain witness
  and checks refutations produced from the symbolic terms, including arithmetic
  lemmas for reciprocal multiplication. Each query also defines the type
  of a violating input. For a bitvector query this includes the assignment,
  word bounds and a proof that the counterexample predicate is true.
  A balanced tree pairs each refutation with its own violation type.
  AnTT checks that every such violation leads to a contradiction.
  The three rows beginning with `link` identify the refutations for each
  comparison by query index. Each link gets its own typed proof. Identical
  queries can serve several links only if both the SMT and AnTT goals
  coincide. Loop validation requires entry, scalar tail and every lifted
  vector width for each of MIR, raw IR, optimized IR and machine code.
  Each comparison uses the proofs for its two endpoints. The
  scalar proof shows that an accepted decision list has exactly one
  active exit, that it is safe, and that the selected values and final
  memories agree. Extensional equality uses only 64-bit addresses,
  matching the arbitrary address in the SMT queries. The
  composition theorem requires the trusted lifter to interpret the sample
  and map any disagreement in each refinement step to one of those violations.
* For a group of four guarded scalar paths, the checker can prove each
  path impossible separately. It combines the four equalities pointwise.
  AnTT checks that the resulting equality starts at the full original
  query and ends at false. This trades extra certificate bytes for less
  work exploring combinations of unrelated branch conditions.
  For large memory queries of the form `guard && (a || b || …)` it
  can also prove every guarded alternative separately. A proof by cases
  on the common guard reconstructs the original refutation. The checker
  falls back to the direct proof for more than 48 alternatives or more
  than 128 KiB of extra proof text.
* Vector proofs separate the predicate on a single byte from the proof
  of the surrounding branches and memory access bounds. When generic
  queries and their proofs have identical AnTT source, they can use one
  module. Each importing module includes the shared digest in its import
  and still proves its own lane predicates and their substitution into
  that query. The receipt hashes the importing module. Replay regenerates
  the dependency and checks both files.
* The frontend, lifters, symbolic execution, term translations, object
  readers, AnTT kernel and its native natural-number extension remain
  trusted. The object readers match the bytes, symbols and supported
  relocations to the disassembly. The AArch64 reader requires at least
  four-byte instruction alignment in the
  [ELF section header](https://gabi.xinuos.com/elf/03-sheader.html).
  Darwin requires the [plain ARM64 subtype](https://github.com/apple-oss-distributions/xnu/blob/main/osfmk/mach/machine.h)
  and a single [macOS build platform](https://github.com/apple-oss-distributions/xnu/blob/main/EXTERNAL_HEADERS/mach-o/loader.h).
  Before using an operand, the validator
  checks the instruction word with an independent ARM64 encoder or decodes
  the x86-64 bytes again, including prefixes and address fields. An
  unrecognized form makes the path incomplete. A later linker, foreign code,
  concurrent clients and source-to-MIR lowering are outside the certificate.

The encoding checks use the conventions in `proofs/src/Arm64Codec.antt`,
the [A64 instruction index](https://www.scs.stanford.edu/~zyedidia/arm64/encodingindex.html),
the [Intel instruction reference](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html),
the [A64 B.cond encoding](https://www.scs.stanford.edu/~zyedidia/arm64/b_cond.html),
and the x86 [conditional jump](https://www.felixcloutier.com/x86/jcc),
[jump](https://www.felixcloutier.com/x86/jmp) and
[move](https://www.felixcloutier.com/x86/mov) references.
See the [LLVM parameter attributes](https://llvm.org/docs/LangRef.html#parameter-attributes)
for the input and result promises checked by the IR interpreter.
The ARM64 byte-sum path widens and adds unsigned lanes before a horizontal
sum. See [USHLL](https://www.scs.stanford.edu/~zyedidia/arm64/ushll_advsimd.html),
[UADDW](https://www.scs.stanford.edu/~zyedidia/arm64/uaddw_advsimd.html) and
[ADDV](https://www.scs.stanford.edu/~zyedidia/arm64/addv_advsimd.html).
The target division rules follow [SDIV](https://www.scs.stanford.edu/~zyedidia/arm64/sdiv.html)
and [IDIV](https://www.felixcloutier.com/x86/idiv).

The current CLI handles standalone contracted Rust functions with Boolean,
integer and byte-slice arguments and a Boolean, integer or unit result.
For Rust `()` the LLVM signature must return `void`. There is no result
register to compare. The unique unit observation still requires defined
execution, a restored stack and equal memory at every byte address. Native validation
covers supported leaf instruction sequences and register conventions.
Unrecognized intrinsics, unmodeled live values, unsupported stack use,
indirect control flow and exhausted proof budgets are errors. Ordinary
builds do not run validation.

## Regression checks

The authoritative proof is `proofs/src/TranslationValidation.antt`. The
standalone backend embeds the section between the two portable proof
markers. The backend tests compare this section byte for byte with the
copy in `mir-llvm/src/tv/` and submit the packaged proof to AnTT. The
Danger library also checks the corollary that imports `ContractElision`
and `Arm64Model`. An installed compiler checks the portable theorem on
every build with validation enabled and on every replay.

To refresh the packaged copy after changing the proof, run this command
from the Danger root.

```sh
awk '/^-- End portable TV proof$/{p=0} p; /^-- Begin portable TV proof$/{p=1}' \
    proofs/src/TranslationValidation.antt >rattle/rattle/tools/mir-llvm/src/tv/TranslationValidation.antt
```

Then run the gate.

```sh
cargo test --manifest-path rattle/rattle/tools/mir-llvm/Cargo.toml --locked
cargo clippy --manifest-path rattle/rattle/tools/mir-llvm/Cargo.toml --all-targets -- -D warnings
cargo test --locked --bin danger verified_codegen::tests
python3 rattle/rattle/tools/mir-llvm/src/tv/check.py
bash proofs/check.sh
```

Set `DANGER_Z3` or put Z3 on `PATH` for local unit tests. Tests build
the bundled AnTT checker if no executable is configured or built. In the
Linux x86-64 GitHub Actions job without Z3, the test binary installs the
same pinned wheel as the workspace tests under Cargo's target directory,
checking the wheel and executable hashes. Release builds use neither
test fallback.

The Python test runs both CLIs with real LLVM tools. It switches `nsw` to
`nuw`, moves a branch threshold in each direction, changes a narrow ABI
extension and alters constants at both compiler stages. It changes a disassembled
return instruction while preserving the object bytes, checks silent tool
failures, alters evidence after a real AnTT verdict and before replay,
substitutes a false UNSAT answer for a real counterexample, and compares the object to
the same LLVM pipeline run separately. On Linux x86-64 it also links a
small caller with the system C compiler and varies unused bits of Boolean
and 16-bit arguments in 327,680 native calls. It tests variable shifts,
dependent bounds, empty domains and a false solver-supplied witness.

### Recheck the finished proof terms on Linux

A second check is available for an object with MIR receipts. Build both
AnTT tools from the same checkout. Use the environment from **Run it**.

```sh
cargo build --locked --release --manifest-path rattle/antt/Cargo.toml -p antt -p antt-core
tv=rattle/rattle/tools/mir-llvm/src/tv
python3 -B "$tv/check_core.py" kernels.o
python3 -B "$tv/check_core_test.py"
```

The first command after the build replays code generation, compares every
receipt digest, then elaborates the proof sources into a fresh cache.
[`antt-core`](../../../../../antt/docs/core-checker.md) checks those
finished terms with both the main and proved kernels, without the elaborator.
It must show the exact statement for every receipt instance with no axioms.
A statement hash refers to definitions by name. Compare `listing_sha256`
as well. It covers all definition hashes printed for that statement,
the statement line and its dependency report, each as UTF-8 with a
final newline. The JSON records the native `nat` extension.
`ANTT_CORE` can point to a separately installed checker. The two kernels
share code and trust the native extension. The lifters and the connection
between the lifted terms and the program still need the compiler replay.

On a different build host, including macOS, run the replay there first.

```sh
python3 -B "$tv/check_core.py" kernels.o --prepare
```

Keep the printed SHA-256 digest with the trusted build record. Copy
`kernels.o` and `kernels.o.tv/` to Linux. Set `REPLAY_SHA256` from that
record, independently of the copy. A digest supplied by the sender of
untrusted files provides no assurance about their origin.

```sh
python3 -B "$tv/check_core.py" kernels.o --from-replay "$REPLAY_SHA256"
```

This mode compares the object and all evidence files against the digest
before checking the terms. It needs only Python and the two AnTT tools
with their library. It reports the compiler replay as external.

### Overflow methods from Rattle MIR

The CLI suite tests all 24 scalar overflow intrinsics on both targets and
rejects swapped signedness and a missing overflow flag. To also check the
three translation steps for the Rattle methods, use the bundle and MIR
cache of an existing release build from the same toolchain. Set
`MIR_CACHE` to the directory containing `tv-release` and `stdlib-built`.
Supply a new output directory. Omit `--native` on a cross build.

```sh
python3 -B rattle/rattle/tools/mir-llvm/src/tv/check_overflow.py \
    kernels.o.tv --output overflow-results --rattle "$DANGER_TOOLCHAIN/bin/rattle" \
    --cache "$MIR_CACHE" --native
```

The 72 functions return the low word, convert the flag to a word or use
both fields in a branch. This test supplies its own `.pfacts` and starts
at MIR. The frontend can still report an undecided contract for these
methods. The native check compares the results with Python integers for
every byte pair and for boundary and random inputs at the wider sizes.

### SQLite kernel integration test

With a local sqlite-danger checkout, run the optional test below. Give it a
new output directory. It also needs `llvm-nm` under `LLVM_BIN`.

```sh
python3 -B rattle/rattle/tools/mir-llvm/src/tv/check_sqlite.py \
    ../sqlite-danger/danger/native/contracts.rs /tmp/sqlite-tv
```

It checks the contracts, invokes both CLIs, compares the two bundles,
replays the certificates, and checks the exported symbols and all three
refinement links for each of the 15 kernels. It runs standalone `opt -O3`
and `llc -O3` on the captured IR and requires byte-identical optimized IR
and objects. Supply `--verified FILE --sha256 DIGEST` and each
`--references FILE` to check a separate Rattle whole-program verdict
against the same function identities, contracts, ABIs and MIR digests.
On Linux pass `--target x86_64` or `--target aarch64` to select the ABI.
The test keeps the object files for linking into a separate SQLite
`speedtest1 --verify` run. It does not modify the SQLite checkout.

### Exercise the SQLite calling convention

Link the object twice with a separate C caller. Use a new output directory.

```sh
python3 -B rattle/rattle/tools/mir-llvm/src/tv/check_sqlite_abi.py \
    /tmp/sqlite-tv/direct.o /tmp/sqlite-abi
```

Repeat with `verdict.o` if available. The test uses Apple clang on macOS,
and `$LLVM_BIN/clang` and LLD on Linux. Set `CLANG` to use a different compiler.
For a Linux ARM64 cross build, pass `--qemu /path/to/qemu-aarch64`. The static
ARM64 Linux caller needs no target libc.

The test replays the TV proofs, requires identical executables and checks
the relocated instructions, referenced data and direct calls to all 15
kernels. On ARM64 it also runs `danger validate-arm64` with the optimized
IR and second executable, checks the symbol ranges and verifies the receipt
digest. The caller compares 6,231,519 results and bytes, including the
untouched part of each output buffer. Any unexpected call into the Rattle
runtime fails this test. These checks exercise a specific C interface and
do not verify the runtime. The output directory keeps both executables,
the replay log, the JSON report and any ARM64 receipt.

### Check a linked SQLite executable

Keep both the stock and candidate `speedtest1` executables unstripped. Build
the candidate from the same SQLite sources with the usual C adapters, hosted
runtime and the verified kernel object in place of all 15 old kernel definitions.
Keep the internal `logest_add_delta` helper when dead stripping, for example
with `-Wl,-u,_logest_add_delta` on Darwin or `-Wl,-u,logest_add_delta` on ELF.
Then run this integration test with a new report path.

```sh
python3 -B rattle/rattle/tools/mir-llvm/src/tv/check_speedtest.py \
    /tmp/sqlite-tv/direct.o ./stock-speedtest1 ./verified-speedtest1 report.json
```

Use the matching LLVM tools, including `llvm-readobj` and `llvm-nm`. For
cross-built AArch64 Linux executables pass `--qemu PATH --sysroot DIR`.
The test replays the proof bundle and compares the actual instruction bytes
of all 15 kernels after applying the supported relocations. It also checks
the referenced constants and requires direct calls or jumps from outside
the group to the 14 public functions. These are static references. Any
single SQL workload can exercise fewer functions.

The report records the executable and object digests, per-symbol evidence
and both sets of verification hashes for the default workload and 13 named
cases. SQLite 3.56 produces empty verification streams for five of these
cases. The test uses a fresh temporary database for each run. The per-function
theorem ends at the object. Linking and running SQLite are additional tests.
