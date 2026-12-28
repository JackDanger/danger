# x86-oracle

This tool computes the expected result of x86 instructions with Rattle's own formal x86 model, the
AnTT version of `x86-model/x86`. It runs an instruction the way the code generators write it
(`compiler/backend/x86/assembler`'s `Instruction`) from given registers and flags, and returns the
registers and flags that result, or the fault. `vectors/*.jsonl` holds the answers for edge-case and
random inputs, so that an A64 harness can replay them against the x86-to-A64 lowering.

| File | What it is |
|---|---|
| `antt/src/Oracle.antt` | The AnTT side. It runs a `Sem Unit` on registers and flags and answers the model's open questions (below). |
| `antt/antt-project.json` | The library `X86Oracle`. It mounts `X86`, `std` and `native` the way `compiler/backend/refinement/model/*` does. |
| `oracle.py` | The driver. It turns an instruction into the model's syntax, writes a batch of cases into one AnTT file, evaluates it with `antt nf`, and parses the answer. |
| `ref.py` | A second, independent reference written from the SDM, in Python. It is used only to cross-check the model and the driver. |
| `gen_vectors.py` | Checks the hand-computed facts, then generates the vector families and compares every case with `ref.py`. |
| `vectors/` | `facts.jsonl` plus one file for each family (`add sub adc sbb and or xor cmp test neg imul mul div idiv shl shr sar setcc cmov`, and from wave 3 `mov movabs cqo zeroextend signextend rorx bits divfit idivfit`). |
| `replay/` | The replay of the vectors against the A64 lowering, natively in a MAP_JIT page (below). |

## Running it

```
export ANTT_CACHE_DIR=/Volumes/StorSSD/rattle/antt-cache-side   # the default if unset
python3 tools/x86-oracle/oracle.py run '{"op":"Alu","alu":"Add","dst":"rax","src":{"reg":"rcx"}}' \
    --reg rax=0x7fffffffffffffff --reg rcx=1 --flags cf=0
python3 tools/x86-oracle/gen_vectors.py facts        # 54 hand-checked facts
python3 tools/x86-oracle/gen_vectors.py all          # facts plus all families, then the vector files
python3 tools/x86-oracle/gen_vectors.py all --only mov,bits   # facts, then only these families
python3 tools/x86-oracle/oracle.py replay tools/x86-oracle/vectors/*.jsonl   # recompute and compare
```

The driver needs the native `antt` at `build/cargo-mac/release/antt`; the `ANTT` variable overrides
it. It runs `antt` under `nice -n 15` with `-j 1`. Case files go to
`/Volumes/StorSSD/rattle/scratch/side-oracle/work/` (`--work` overrides it). They sit there with an
`antt-project.json` that uses absolute mounts.

## How the model is used

- **Machine state.** The state is `X86.State.Regs.Regs`. Its `gpr` field is a `Table Gpr (Bits 64)`
  and `flags` is a record with `cf pf af zf sf of df`. `Oracle.setup r values cf pf af zf sf of`
  overwrites only those two fields of an *abstract* `r`.
- **Executing one instruction.** `Instr.exec` dispatches each family to its own function:
  `X86.Insn.General.{Arithmetic,Shift,BitOps,Move}.run : <family> → Sem Unit`. The oracle calls
  those functions directly, which skips the ENDBR check of `Instr.dispatch` and the import of every
  SIMD, x87 and system module. `Sem.run m cpu regs : Prog Regs` gives a tree of requests (the free
  monad in `Machine/Prog.antt`). `Oracle.drive` interprets that tree and answers two kinds of
  request:
  - `Req.any bound` (an open number) is answered with its least or its greatest value.
  - `Req.choice d` is answered `true` when `d` is `Choice.free _`, meaning an undefined flag or result
    may be any value. Every other choice (for example `sarFreesOverflow` or `cmovSkipsLoad`) is
    answered both ways.
  - Any other request (memory, persist, APIC and so on) ends the run with code 3. A case like that
    comes out as `"fault": "mixed"` and shows that the instruction does something this oracle
    doesn't model.
- **Eight policies.** Each case runs eight times: vendor Intel or AMD × other choices shown or not
  × open numbers least or greatest. The CPU model `c` stays a λ-variable apart from its `vendor`,
  so a run that consults anything else about the chip stays stuck in the normal form, and the
  parser refuses it.
- **Undefined values.** An undefined flag comes out 0 under "least" and 1 under "greatest". Any
  register or flag that differs between the eight runs is listed in `undefined` and given no value.
  When it differs only between vendors, `vendor_dependent` also gives each vendor's value.
- **Output.** `antt nf` prints `λ c r. [[...]]`, a list of lists of numerals. Each run is
  `0 ∷ 16 registers ∷ CF PF AF ZF SF OF DF`, or `1 ∷ vector` for a fault (`#DE` = 0), `2` for
  another exit, or `3` for an unanswered request.

The instruction is built directly as the model's syntax (`X86.Syntax.General`), not decoded from
bytes. So the driver's `term()` is what says which model instruction an assembler `Instruction`
means. Nothing checks that mapping against `encode.rt` yet. `X86.Decode.Encodable.decodeBytes` on
`spec.encode`'s bytes would check it. The mapping it uses:

| Assembler | Model |
|---|---|
| `Alu(op, r, Reg/Imm)` | `alu add/sub/and/or/xor b64 (inPlace (reg r src))`. `Adc`/`Sbb` map to `withCarry`, and `Cmp` to `cmp`. An immediate is the i32 sign-extended to the width. |
| `Imul(r, Reg s)` / `Imul(r, Imm n)` | `imul b64 (inPlace r) s` / `imulImm b64 r r n` (`imul r, r, imm32`, as `encode.rt` does) |
| `Mul(s)`, `Div(s)`, `Idiv(s)` | `mul unsigned b64 s`, `div unsigned/signed b64 s` (`rdx:rax`) |
| `Shift(op, r)` / `ShiftImm(op, r, k)` | `shift shl/shr/sar b64 (inPlace r) cl / (imm k)` |
| `Set(c, r)` | `setcc c (reg (low r))` at 8 bits: the low byte, so SIL/DIL and so on take a REX prefix, and the other bytes are kept |
| `Cmov(c, r, s)` | `cmovcc c b64 (inPlace r) s` |
| `Mov(r, Reg/Imm)` / `MovAbs(r, n)` | `mov b64 r, r/imm` (the i32 sign-extended, as `encode.rt`'s `constant(sign_extended(n))`) |
| `Cqo` | `cwd` at 64 bits (`cqo`) |
| `ZeroExtend(r, w)` | `movzx r32, r8/r16` for 8 and 16 bits, `mov r32, r32` for 32, `mov r64, r64` for 64, as `encode.rt` encodes them |
| `SignExtend(r, w)` | `movsx r64, r8/r16`, `movsxd r64, r32`, and `mov r64, r64` for 64 |
| `Rorx(r, k)` | `rorx r64, r, k` (destination and source the same register, as `encode.rt` writes it) |
| `Bits(op, r, s)` | `popcnt`/`lzcnt`/`tzcnt r64, s` |

The JSON also takes `"width"` (8/16/32/64; the default is 64) and `Test`, `Neg`, `Not`, `Inc`,
`Dec` and `ImulWide` (one-operand `imul`). The assembler has none of these; they are there for the
facts and for `neg`.

## Vector format

Each line of `vectors/<family>.jsonl` holds one case:

```
{"id": "add-0007", "asm": "add r9, rbx", "insn": {"op":"Alu","alu":"Add","dst":"r9","src":{"reg":"rbx"}},
 "in":  {"regs": {"rax": "0x…", … all 16 …}, "flags": {"cf":0,"pf":1,"af":0,"zf":0,"sf":1,"of":0}},
 "out": {"fault": null, "regs": {"r9": "0x…"}, "flags": {"cf":1,"pf":0,"af":1,"zf":0,"sf":0,"of":1},
         "undefined": []}}
```

To replay a case:

1. Set all sixteen registers and the six flags; DF is 0.
2. Run `insn`.
3. If `out.fault` is set (only `"#DE"` here), the instruction must trap and change no register. A
   fault drops the instruction's register changes in the model.
4. Otherwise, each register in `out.regs` must have that value and every other register must keep
   its input value. Each flag in `out.flags` must match. A flag in `out.undefined` may be anything,
   and it is also absent from `out.flags`.

`facts.jsonl` adds `why`. A harness that reads the flags through `Set` and has no PF or AF (like
P3.4b's) compares only the flags it can read. `rsp` is never an operand in the older families, but it does carry a random
value. In the wave-3 families (`mov movabs zeroextend signextend rorx bits`) about one operand in ten
is rsp, since the A64 lowering has its own path for sp.

## Checks done, and their results (2026-12-18)

- **54 hand-computed facts.** All 54 pass against both the model and `ref.py`. They include:
  - 32-bit `0x7fffffff+1`, which sets OF and SF but not CF, and clears the upper half; the same sum
    in 64 bits does not overflow.
  - `sub 0, 1`, which sets CF, SF, AF and PF.
  - `INT64_MAX+1` and `INT64_MIN-1`.
  - `xor r,r`.
  - `adc`/`sbb` with a carry in.
  - `neg 0` and `neg INT64_MIN`.
  - Overflow of `imul`.
  - `mul` of `(2^64-1)^2`.
  - `#DE` for a zero divisor, a quotient of `2^64` and `INT64_MIN/-1`.
  - The truncation of `idiv` (`-7/2 = -3 r -1`).
  - Shift counts taken mod 64: a count of 64 changes nothing and keeps the flags.
  - OF for a shift by 1.
  - `setcc` keeping the upper bytes.
  - A 32-bit `cmov` that is not taken still clearing the upper half.

  A deliberately wrong fact (`sub 0,1` claimed to leave CF clear) fails as it should.
- **4411 generated cases in 19 families.** All of them agree with `ref.py`: registers, defined
  flags, and exactly which flags are undefined. 159 of them are `#DE` cases. `setcc` and `cmov`
  cover all 16 conditions × all 32 combinations of CF ZF SF OF PF. `oracle.py replay` reproduces all
  4465 lines.
- **Wave 3: Mov, MovAbs, Cqo, ZeroExtend, SignExtend, Rorx, Bits.** `ref.py` has them from the SDM
  (popcnt clears every flag but ZF; lzcnt and tzcnt set CF for a zero source and ZF for a zero result
  and leave OF SF PF AF undefined; rorx and the moves change no flag). 21 more hand facts (75 in all)
  pass against the model and `ref.py`; three deliberately wrong ones (movsxd zero-extending, lzcnt 0
  without CF, rorx clearing CF) fail. The new families, `mov` 211, `movabs` 150, `cqo` 87,
  `zeroextend` 176, `signextend` 176, `rorx` 112, `bits` 225, plus `divfit` 150 and `idivfit` 150
  (divisions inside the A64 lowering's contract), all agree with `ref.py`. About one operand in ten
  of the move-like families is rsp. They come from their own random stream (seed + 3), so `all`
  still writes the older files byte for byte: a full regeneration into scratch was identical for
  every file. `oracle.py replay` reproduces all 5923 lines.
- **Speed.** The speed is measured under `nice -n 15`, at `-j 1`, on a machine that was otherwise
  busy. With 200 cases a batch and 8 runs per case, it takes about 0.4 s of `antt` per 200 cases.
  All 4411 cases took 7.5–8.8 s, or about 30,000–35,000 cases per minute. A single `run` takes
  about 0.15–0.3 s, almost all of it the cost of starting `antt` and loading the cache. The first
  `antt check` of the 92 imported X86 modules, from an empty cache, took under a second.

## Limits

- Only register and immediate operands are covered. There is no memory, so there is no `Load`,
  `Store`, `Locked` or `Alu` with `Mem`. A memory operand would need `Req.translate`/`load`/`store`
  answered in `Oracle.drive`.
- All non-free choices in one run get the same answer. A combination where some are shown and
  others are not is not tried, and neither are open numbers between least and greatest. This could
  hide undefinedness that only appears under mixed answers.
- The X86 source is `build/x86-model/x86`, mounted through
  `compiler/backend/refinement/model/source/x86`. That folder is the copy of
  `x86-model/x86/antt/X86` that Rattle builds against; it lacks the license headers, which
  `build/x86-model/HEADERS` keeps. Mounting `x86-model/x86/antt` itself would need the
  `x86-model/antt.lib` link that `env.sh` makes, and that link is not there.
- The vectors are 64-bit, as the assembler's instructions are, except for the facts.

## Replaying against the A64 lowering (`replay/`)

`replay/run.sh` builds `replay/harness.c` with UBSan and the encoder twin's operator asserts, then runs
`replay/replay.py` over `vectors/*.jsonl` (or the files given). It needs only clang and python3 and
runs natively on arm64 macOS. The build and the binary go to `/Volumes/StorSSD/rattle/scratch/w3-oracle/replay/`,
or to `REPLAY_OUT`.

| File | What it is |
|---|---|
| `replay/lower.c` | A copy of wave 2 P3.4b's C twin of `compiler/backend/arm64/assembler/src/encode.rt` (scratch `w2-P3.4b/lower.c`, sha1 `9e26e193…`). Its include now points at the crate's own `tests/ref/ref.c`, so the flag tracker under test is the crate's current one (`flags.rt`'s twin). |
| `replay/harness.c` | Reads one case a line, lowers it with `encode` from a given flags state, runs the words in a MAP_JIT page and prints registers, NZCV, sentinels and the conditions read back. It makes no judgement. |
| `replay/replay.py` | Turns vectors into cases, compares the results with each vector's `out`, and prints the tables and the mismatches. |
| `replay/mutate.py` | The negative control: it plants one bug at a time in a scratch copy of `lower.c` or `ref.c` and requires the replay to fail. |

How one vector is replayed:

1. **Is there an assembler form?** `Test`, `Neg` and widths other than 64 (outside the extensions)
   have none, and neither have the conditions `Overflow`, `NoOverflow`, `Sign` and `NoSign`, because
   `Condition` has only 12 conditions. These vectors are counted as "no-form".
2. **Is it inside the lowering's contract?** encode.rt does not trap where x86 raises `#DE`, and its
   `Div`/`Idiv` assume that rdx holds only the extension of rax (0, or the sign of rax). Vectors
   outside that contract are counted as "outside" and not run. `divfit`/`idivfit` cover the inside.
3. **Input flags states.** Each vector runs once for every tracker state that can stand for its
   input flags: SubLike (C = !CF), AddLike (C = CF), Logic if CF = OF = 0, Float (N = V = PF,
   C = !CF) if SF = OF = 0, and Unknown for ops that read no flags. NZCV is set to match. Set and
   Cmov on Parity/NoParity run only from Float, since the tracker refuses parity after an integer op
   by design.
4. **Run.** The sixteen x86 registers go into their mapped A64 registers. rsp is sp and keeps the
   vector's value, so a signal handler runs on its own stack. The other loaded A64 registers hold
   sentinels; x16 and x17 are the lowering's scratch.
5. **Compare.**
   - All sixteen registers.
   - No unmapped register changed.
   - The flags that the tracker state after the words keeps live, decoded from NZCV, wherever the
     vector defines them. SubLike, AddLike and Logic keep CF ZF SF OF; Float keeps CF ZF PF and
     SF = OF = 0; Unknown keeps nothing.
   - Every condition the tracker allows afterwards, read through `flags_condition` and `cset` from
     the same NZCV, wherever the vector defines the flags the condition needs.

   A flag that x86 defines but the state after the words does not keep is counted as "dropped" (by
   design for shifts, multiplies, divisions and Bits, which leave Unknown). In no case did the
   tracker keep a flag that x86 leaves undefined.

Result (2026-12-18, `replay/run.sh`):

```
5923 vectors, 16184 runs, 16184 pass, 0 mismatch, 550 without an assembler form, 348 outside the contract
```

Every family passes, the old ones and the new ones (258,944 register values, 38,036 flag values
and 94,870 conditions compared). The tracker table that it prints shows the following:
- Add and Adc leave AddLike, Sub, Sbb and Cmp leave SubLike, and And, Or and Xor leave Logic, from any
  input state.
- Set and Cmov keep the input state. The exception is BelowOrEqual/Above after AddLike or Logic,
  where the CFINV they emit turns the state into SubLike.
- Mov, MovAbs, Cqo, ZeroExtend, SignExtend and Rorx keep the input state and NZCV.
- Imul, Mul, Div, Idiv, the shifts and Bits leave Unknown.

`replay/mutate.py` plants 23 mutations, 18 in the lowering and 5 in the tracker. Among them are a
missing tst after or/xor, the polarity of negative immediates, sar as lsr, set writing 16 bits, smulh,
udiv for idiv, counts mod 32, rorx clobbering NZCV, ubfx for sbfx, cls for lzcnt, a missing addv,
swapped cmov operands, zero-extended imm32, the two sp paths, and the tracker's Below polarity, CFINV
before adc/sbb and before BelowOrEqual, and Logic's carry. All 23 are caught.
