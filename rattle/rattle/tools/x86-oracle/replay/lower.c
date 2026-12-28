// Copied from /Volumes/StorSSD/rattle/scratch/w2-P3.4b/lower.c (sha1 9e26e193251aee3cd5a1af3b67ddb0e2bb3d9f6d),
// wave-2 P3.4b's C twin of compiler/backend/arm64/assembler/src/encode.rt. The only change: the include
// below points at the crate's current tests/ref/ref.c (flags.rt and machine.rt's C twin) instead of the
// snapshot machine-ref.c, so the flag tracker under test is the crate's. Do not fix lowering bugs here;
// report them against encode.rt (see README.md).
//
// C reference for compiler/backend/arm64/assembler/src/encode.rt (P3.4b): the x86-shaped integer, memory
// and control instructions lowered to A64 words. encode.rt is a line-by-line translation of this file.
//
// It includes machine-ref.c, a snapshot of P3.4ac's C reference for the crate's flags.rt, machine.rt and
// assembler.rt (tests/ref/ref.c, its include pointed at a64.c, the C twin of arm64_encode), so the names
// are theirs: `put` writes a word to the code (`Buf`), `Flags` is the flags state, `flags_condition` and
// `flags_carry` read it, `machine_x` is the register map. The x86 names follow instruction.rt, with a
// prefix where they would collide with an A64 name in C (AluAdd for AluOp::Add, and so on).
//
// Register map (PLAN.md section 0): Rdi Rsi Rdx Rcx R8 R9 -> x0..x5, Rax x6, R10 x7, R11 x8, Rbx x19,
// R12 x20, R13 x21, R14 x28, R15 x27, Rbp x29, Rsp sp. x16 and x17 are this file's scratch, v16 too
// (popcount). x18 is never used.
//
// Flags. x86 has CF as the borrow of a subtraction, A64 has C as its inverse. The flags state says how the
// last flag-setting instruction relates the A64 flags to x86's: KAddLike (C == CF, N Z V == SF ZF OF),
// KSubLike (C == !CF), KLogic (C == V == 0, as x86's CF == OF == 0 after and/or/xor), KFloat, KUnknown.
// flags_condition gives the A64 condition (after a CFINV where needed); a read in KUnknown aborts.

#include "../../../compiler/backend/arm64/assembler/tests/ref/ref.c"

// ---- The parts of x86/assembler's instruction.rt that machine-ref.c doesn't declare

typedef enum { SrcReg, SrcMem, SrcImm } SourceKind;
typedef struct { SourceKind kind; Register reg; Address mem; int32_t imm; } Source;
typedef enum { Shl, Shr, Sar } ShiftOp;
typedef enum { Popcnt, Lzcnt, Tzcnt } BitsOp;

typedef enum {
  IMov, IMovAbs, ILea, ILeaWide, ILoad, IStore, IZeroExtend, ISignExtend, IAlu, IImul, ICqo, IMul, IDiv,
  IIdiv, IShift, IShiftImm, IRorx, ISet, ICmov, IBits, IRet, IUd2, IPause
} IKind;

typedef struct {
  IKind kind;
  Register r, from;  // first and second register
  Source src;
  Address at;
  Width width;
  AluOp alu;
  ShiftOp shift;
  BitsOp bits;
  Condition cond;
  u64 n;  // MovAbs, LeaWide, ShiftImm/Rorx count
} Instruction;

// ======================================================================================================
// encode.rt
// ======================================================================================================

// Scratch registers. x16 holds a value on its way to or from sp, x17 an operand or an offset.
#define TEMP 16u
#define OPERAND 17u
// The vector register for popcount.
#define VTEMP 16u

// The A64 number of an x86 register; 31 for rsp, which only some fields read as sp.
u32 number(Register r) {
  switch (r) {
    case Rax: return 6;
    case Rcx: return 3;
    case Rdx: return 2;
    case Rbx: return 19;
    case Rsp: return SP;
    case Rbp: return 29;
    case Rsi: return 1;
    case Rdi: return 0;
    case R8: return 4;
    case R9: return 5;
    case R10: return 7;
    case R11: return 8;
    case R12: return 20;
    case R13: return 21;
    case R14: return 28;
    case R15: return 27;
  }
  abort();
}

static bool is_sp(Register r) { return r == Rsp; }

// `r` as a register that any field reads: sp goes to `scratch` first.
u32 readable(Buf *out, Register r, u32 scratch) {
  if (is_sp(r)) {
    put(out, mov_sp(X, scratch, SP));
    return scratch;
  }
  return number(r);
}

// Where to write `r`: TEMP for sp, which `written` then moves.
u32 writable(Register r) { return is_sp(r) ? TEMP : number(r); }

void written(Buf *out, Register r) {
  if (is_sp(r)) {
    put(out, mov_sp(X, SP, TEMP));
  }
}

void materialize(Buf *out, u32 rd, u64 value) {
  u32 words[MAX_MATERIALIZE];
  size_t end = imm_materialize(rd, value, X, words, 0);
  for (size_t i = 0; i < end; i++) {
    put(out, words[i]);
  }
}

// The sign-extended 64 bits of a 32-bit number.
u64 extended(int32_t n) { return cast_unsigned((i64)n); }

// A load or store of rt at the address. An offset that no form holds goes to OPERAND.
void access(Buf *out, Access op, Bytes b, u32 rt, Address at) {
  Offset form = imm_offset_form((i64)at.offset, b);
  OptU32 direct = load_store_offset(op, b, rt, number(at.base), form);
  if (direct.some) {
    put(out, direct.value);
  } else {
    materialize(out, OPERAND, extended(at.offset));
    put(out, load_store_reg(op, b, rt, number(at.base), OPERAND, IndexLsl, false));
  }
}

// rd = rn + offset, where either may be sp, and the flags stay.
void add_offset(Buf *out, u32 rd, u32 rn, int32_t offset) {
  i64 wide = (i64)offset;
  Arith op = wide >= 0 ? Add : Sub;
  u64 size = wide >= 0 ? cast_unsigned(wide) : cast_unsigned(-wide);
  OptU32 one = imm_arith(size);
  if (one.some) {
    put(out, arith_imm(X, op, rd, rn, one.value));
    return;
  }
  OptSplit two = imm_split_arith(size);
  if (two.some) {
    put(out, arith_imm(X, op, rd, rn, two.value.high));
    put(out, arith_imm(X, op, rd, rd, two.value.low));
    return;
  }
  materialize(out, TEMP, extended(offset));
  put(out, arith_ext(X, Add, rd, rn, TEMP, Sxtx, 0));
}

// A second operand in a register: OPERAND for a number or memory.
u32 operand(Buf *out, Source src) {
  switch (src.kind) {
    case SrcReg: return readable(out, src.reg, OPERAND);
    case SrcMem: access(out, Load, Eight, OPERAND, src.mem); return OPERAND;
    case SrcImm:
      if (src.imm == 0) {
        return ZR;
      }
      materialize(out, OPERAND, extended(src.imm));
      return OPERAND;
  }
  abort();
}

// Add, Sub and Cmp. ADDS gives x86's CF in C and SUBS its inverse, whichever of the two the number's sign
// picks, so the state follows the x86 operation.
void arith(Buf *out, Flags *flags, AluOp op, Register r, Source src) {
  bool adding = op == AluAdd;
  Flags after = adding ? KAddLike : KSubLike;
  u32 rd = op == AluCmp ? ZR : number(r);
  // ADDS and SUBS can't write sp, so a change of rsp keeps no flags.
  bool quiet = is_sp(r) && op != AluCmp;
  if (src.kind == SrcImm) {
    i64 n = (i64)src.imm;
    u64 size = n >= 0 ? cast_unsigned(n) : cast_unsigned(-n);
    OptU32 field_ = imm_arith(size);
    if (field_.some) {
      bool add = adding == (n >= 0);
      Arith a = quiet ? (add ? Add : Sub) : (add ? Adds : Subs);
      put(out, arith_imm(X, a, rd, number(r), field_.value));
      *flags = quiet ? KUnknown : after;
      return;
    }
  }
  u32 rm = operand(out, src);
  Arith a = quiet ? (adding ? Add : Sub) : (adding ? Adds : Subs);
  if (is_sp(r)) {
    put(out, arith_ext(X, a, rd, SP, rm, Uxtx, 0));
  } else {
    put(out, arith_reg(X, a, rd, number(r), rm, Lsl, 0));
  }
  *flags = quiet ? KUnknown : after;
}

// And, Or and Xor. ORR and EOR set no flags, so a TST of the result sets them as x86 does.
void logic(Buf *out, Flags *flags, AluOp op, Register r, Source src) {
  Logic l = op == AluAnd ? Ands : op == AluOr ? Orr : Eor;
  u32 rd = writable(r);
  u32 rn = readable(out, r, TEMP);
  OptU32 mask = NONE32;
  if (src.kind == SrcImm) {
    mask = imm_bitmask(extended(src.imm), X);
  }
  if (mask.some) {
    put(out, logic_imm(X, l, rd, rn, mask.value));
  } else {
    u32 rm = operand(out, src);
    put(out, logic_reg(X, l, false, rd, rn, rm, Lsl, 0));
  }
  if (l != Ands) {
    put(out, logic_reg(X, Ands, false, ZR, rd, rd, Lsl, 0));
  }
  written(out, r);
  *flags = KLogic;
}

// Adc and Sbb: the carry in is put in the polarity that ADCS or SBCS reads.
void with_carry(Buf *out, Flags *flags, AluOp op, Register r, Source src) {
  bool adding = op == AluAdc;
  u32 rm = operand(out, src);
  u32 rd = writable(r);
  u32 rn = readable(out, r, TEMP);
  flags_carry(out, flags, adding ? KAddLike : KSubLike);
  put(out, carry(X, adding ? Adds : Subs, rd, rn, rm));
  written(out, r);
  *flags = adding ? KAddLike : KSubLike;
}

void alu(Buf *out, Flags *flags, AluOp op, Register r, Source src) {
  switch (op) {
    case AluAdd: case AluSub: case AluCmp: arith(out, flags, op, r, src); return;
    case AluAnd: case AluOr: case AluXor: logic(out, flags, op, r, src); return;
    case AluAdc: case AluSbb: with_carry(out, flags, op, r, src); return;
  }
}

// r = value.
void set_constant(Buf *out, Register r, u64 value) {
  u32 rd = writable(r);
  materialize(out, rd, value);
  written(out, r);
}

void mov(Buf *out, Register r, Source src) {
  switch (src.kind) {
    case SrcReg:
      if (is_sp(r) || is_sp(src.reg)) {
        put(out, mov_sp(X, number(r), number(src.reg)));
      } else {
        put(out, mov_reg(X, number(r), number(src.reg)));
      }
      return;
    case SrcMem: {
      u32 rd = writable(r);
      access(out, Load, Eight, rd, src.mem);
      written(out, r);
      return;
    }
    case SrcImm: set_constant(out, r, extended(src.imm)); return;
  }
}

// Adds a signed 32-bit number in a sequence of fixed length, so that the number can be patched.
void lea_wide(Buf *out, Register r, u32 n) {
  put(out, move_wide(X, Movz, TEMP, 0, n & 0xFFFF));
  put(out, move_wide(X, Movk, TEMP, 1, n >> 16));
  put(out, arith_ext(X, Add, number(r), number(r), TEMP, Sxtw, 0));
}

void load(Buf *out, Register r, Width width, Address from) {
  u32 rd = writable(r);
  access(out, Load, bytes_of(width), rd, from);
  written(out, r);
}

void store(Buf *out, Width width, Address to, Register r) {
  u32 rt = readable(out, r, TEMP);
  access(out, Store, bytes_of(width), rt, to);
}

// The low bits, extended. Bits64 changes nothing.
void extend(Buf *out, Register r, Width width, bool is_signed) {
  if (width == Bits64) {
    return;
  }
  u32 rd = writable(r);
  u32 rn = readable(out, r, TEMP);
  if (is_signed) {
    put(out, sbfx(X, rd, rn, 0, bits_of(width)));
  } else {
    put(out, ubfx(X, rd, rn, 0, bits_of(width)));
  }
  written(out, r);
}

void imul(Buf *out, Flags *flags, Register r, Source src) {
  u32 rm = operand(out, src);
  u32 rd = writable(r);
  u32 rn = readable(out, r, TEMP);
  put(out, mul(X, rd, rn, rm));
  written(out, r);
  *flags = KUnknown;
}

// rdx:rax = rax * r, unsigned. The high half goes to TEMP first, since r may be rax or rdx.
void mul_wide(Buf *out, Flags *flags, Register r) {
  u32 rm = readable(out, r, OPERAND);
  put(out, three_source(X, Umulh, TEMP, number(Rax), rm, ZR));
  put(out, mul(X, number(Rax), number(Rax), rm));
  put(out, mov_reg(X, number(Rdx), TEMP));
  *flags = KUnknown;
}

// rax = rax / r, rdx = rax % r, where rdx holds only the extension of rax (zeros for Div, the sign for
// Idiv), as every caller arranges. A zero divisor gives a quotient of 0 and MIN / -1 gives MIN, where x86
// would trap; callers rule both out.
void divide(Buf *out, Flags *flags, Register r, bool is_signed) {
  u32 rm = readable(out, r, OPERAND);
  put(out, two_source(X, is_signed ? Sdiv : Udiv, TEMP, number(Rax), rm));
  put(out, three_source(X, Msub, number(Rdx), TEMP, rm, number(Rax)));
  put(out, mov_reg(X, number(Rax), TEMP));
  *flags = KUnknown;
}

// By cl; A64 takes the count modulo 64, as x86 does.
void shift(Buf *out, Flags *flags, ShiftOp op, Register r) {
  TwoSource s = op == Shl ? Lslv : op == Shr ? Lsrv : Asrv;
  u32 rd = writable(r);
  u32 rn = readable(out, r, TEMP);
  put(out, two_source(X, s, rd, rn, number(Rcx)));
  written(out, r);
  *flags = KUnknown;
}

void shift_by(Buf *out, Flags *flags, ShiftOp op, Register r, u32 count) {
  u32 rd = writable(r);
  u32 rn = readable(out, r, TEMP);
  u32 by = count & 63;
  switch (op) {
    case Shl: put(out, lsl_imm(X, rd, rn, by)); break;
    case Shr: put(out, lsr_imm(X, rd, rn, by)); break;
    case Sar: put(out, asr_imm(X, rd, rn, by)); break;
  }
  written(out, r);
  *flags = KUnknown;
}

void rorx(Buf *out, Register r, u32 count) {
  u32 rd = writable(r);
  u32 rn = readable(out, r, TEMP);
  put(out, ror_imm(X, rd, rn, count & 63));
  written(out, r);
}

// Only the low byte changes.
void set(Buf *out, Flags *flags, Condition condition, Register r) {
  Cond c = flags_condition(out, flags, condition);
  put(out, cset(W, OPERAND, c));
  u32 rd = writable(r);
  readable(out, r, TEMP);
  put(out, bfi(X, rd, OPERAND, 0, 8));
  written(out, r);
}

void cmov(Buf *out, Flags *flags, Condition condition, Register r, Register from) {
  Cond c = flags_condition(out, flags, condition);
  u32 rm = readable(out, from, OPERAND);
  u32 rd = writable(r);
  u32 rn = readable(out, r, TEMP);
  put(out, select_(X, Csel, rd, rm, rn, c));
  written(out, r);
}

void bits(Buf *out, Flags *flags, BitsOp op, Register r, Register from) {
  u32 rn = readable(out, from, OPERAND);
  u32 rd = writable(r);
  switch (op) {
    case Popcnt:
      put(out, convert(X, FD, FromGeneral, VTEMP, rn));
      put(out, count_bytes(VTEMP, VTEMP));
      put(out, add_bytes(VTEMP, VTEMP));
      put(out, convert(X, FD, ToGeneral, rd, VTEMP));
      break;
    case Lzcnt: put(out, one_source(X, Clz, rd, rn)); break;
    case Tzcnt:
      put(out, one_source(X, Rbit, OPERAND, rn));
      put(out, one_source(X, Clz, rd, OPERAND));
      break;
  }
  written(out, r);
  *flags = KUnknown;
}

void encode(Buf *out, Flags *flags, Instruction i) {
  switch (i.kind) {
    case IMov: mov(out, i.r, i.src); return;
    case IMovAbs: set_constant(out, i.r, i.n); return;
    case ILea: add_offset(out, number(i.r), number(i.at.base), i.at.offset); return;
    case ILeaWide: lea_wide(out, i.r, (u32)i.n); return;
    case ILoad: load(out, i.r, i.width, i.at); return;
    case IStore: store(out, i.width, i.at, i.r); return;
    case IZeroExtend: extend(out, i.r, i.width, false); return;
    case ISignExtend: extend(out, i.r, i.width, true); return;
    case IAlu: alu(out, flags, i.alu, i.r, i.src); return;
    case IImul: imul(out, flags, i.r, i.src); return;
    case ICqo: put(out, asr_imm(X, number(Rdx), number(Rax), 63)); return;
    case IMul: mul_wide(out, flags, i.r); return;
    case IDiv: divide(out, flags, i.r, false); return;
    case IIdiv: divide(out, flags, i.r, true); return;
    case IShift: shift(out, flags, i.shift, i.r); return;
    case IShiftImm: shift_by(out, flags, i.shift, i.r, (u32)i.n); return;
    case IRorx: rorx(out, i.r, (u32)i.n); return;
    case ISet: set(out, flags, i.cond, i.r); return;
    case ICmov: cmov(out, flags, i.cond, i.r, i.from); return;
    case IBits: bits(out, flags, i.bits, i.r, i.from); return;
    case IRet: put(out, ret()); return;
    case IUd2: put(out, udf(0)); return;
    // ISB rather than YIELD, which Apple's cores treat as a NOP: Rust's spin_loop chose the same.
    case IPause: put(out, barrier(Isb, SY)); return;
  }
}
