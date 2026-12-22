// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The instructions that we emit. Each works on all 64 bits unless it has a width or a precision.
//!
//! An explicit discriminant is the number that the encoding uses.

#[derive(Clone, Copy)]
pub enum Register {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}

#[derive(Clone, Copy)]
pub enum Xmm {
    Xmm0 = 0,
    Xmm1 = 1,
    Xmm2 = 2,
    Xmm3 = 3,
    Xmm4 = 4,
    Xmm5 = 5,
    Xmm6 = 6,
    Xmm7 = 7,
}

#[derive(Clone, Copy)]
pub struct Address {
    pub base: Register,
    pub offset: i32,
}

#[derive(Clone, Copy)]
pub enum Source {
    Reg(Register),
    Mem(Address),
    Imm(i32),
}

#[derive(Clone, Copy)]
pub enum Width {
    Bits8,
    Bits16,
    Bits32,
    Bits64,
}

#[derive(Clone, Copy)]
pub enum Precision {
    Single,
    Double,
}

#[derive(Clone, Copy)]
pub enum AluOp {
    Add = 0,
    Or = 1,
    Adc = 2,
    Sbb = 3,
    And = 4,
    Sub = 5,
    Xor = 6,
    Cmp = 7,
}

#[derive(Clone, Copy)]
pub enum ShiftOp {
    Shl = 4,
    Shr = 5,
    Sar = 7,
}

#[derive(Clone, Copy)]
pub enum BitsOp {
    Popcnt,
    Lzcnt,
    Tzcnt,
}

#[derive(Clone, Copy)]
pub enum LockedOp {
    Swap,
    /// Also leaves the old value in the register.
    Add,
    /// Stores if the old value equals `rax`, and otherwise leaves it in `rax`.
    CompareSwap,
}

#[derive(Clone, Copy)]
pub enum Rounding {
    TiesEven = 0,
    TowardNegative = 1,
    TowardPositive = 2,
    TowardZero = 3,
}

/// `Sqrt` and `Round` read only their second operand.
#[derive(Clone, Copy)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    Round(Rounding),
}

/// A test of the last comparison. "Below" and "above" are unsigned, and parity means a NaN.
#[derive(Clone, Copy)]
pub enum Condition {
    Below = 2,
    AboveOrEqual = 3,
    Equal = 4,
    NotEqual = 5,
    BelowOrEqual = 6,
    Above = 7,
    Parity = 10,
    NoParity = 11,
    Less = 12,
    GreaterOrEqual = 13,
    LessOrEqual = 14,
    Greater = 15,
}

/// An instruction that names an address by its distance from the next instruction.
#[derive(Clone, Copy)]
pub enum RelativeOp {
    Jump,
    JumpIf(Condition),
    Call,
    LoadAddress(Register),
}

/// As in Intel's syntax, the destination comes first.
#[derive(Clone, Copy)]
pub enum Instruction {
    Mov(Register, Source),
    MovAbs(Register, u64),
    Lea(Register, Address),
    /// Adds a signed 32-bit number and keeps the flags. The number takes four bytes, unless the
    /// register is `rsp`.
    LeaWide(Register, u32),
    /// Zero-extends what it reads.
    Load(Register, Width, Address),
    Store(Width, Address, Register),
    ZeroExtend(Register, Width),
    SignExtend(Register, Width),

    Alu(AluOp, Register, Source),
    Imul(Register, Source),
    /// Sign-extends `rax` into `rdx`.
    Cqo,
    /// Multiplies `rax`, and leaves the product in `rdx:rax`.
    Mul(Register),
    /// Divides `rdx:rax`, and leaves the quotient in `rax` and the remainder in `rdx`.
    Div(Register),
    Idiv(Register),
    /// Shifts by `cl`.
    Shift(ShiftOp, Register),
    ShiftImm(ShiftOp, Register, u8),
    /// Rotates right, and keeps the flags.
    Rorx(Register, u8),
    /// Sets the low byte to 1 or 0.
    Set(Condition, Register),
    Cmov(Condition, Register, Register),
    Bits(BitsOp, Register, Register),
    Locked(LockedOp, Width, Address, Register),

    ToXmm(Xmm, Register),
    /// Zero-extends the float's bits.
    FromXmm(Precision, Register, Xmm),
    Float(FloatOp, Precision, Xmm, Xmm),
    /// Adds the product of the last two to the first, and rounds once.
    MulAdd(Precision, Xmm, Xmm, Xmm),
    Ucomis(Precision, Xmm, Xmm),
    /// The integer is signed.
    IntToFloat(Precision, Xmm, Register),
    /// Rounds toward zero, to a signed integer.
    FloatToInt(Precision, Register, Xmm),
    /// Converts to this precision from the other.
    FloatToFloat(Precision, Xmm, Xmm),

    /// Reads 32 bytes into `ymm15`.
    LoadWide(Address),
    /// Writes the 32 bytes of `ymm15`.
    StoreWide(Address),
    /// Fills each quarter of `ymm15` with whether it is the same in these 32 bytes.
    EqualWide(Address),
    /// Gives the top bit of each quarter of `ymm15`.
    SignsWide(Register),
    /// Puts the low word in each quarter of `ymm15`.
    SpreadWide(Xmm),
    /// Clears the vector registers above their low 16 bytes, so that narrower code isn't slowed.
    ClearHighHalves,

    /// The distance is in two's complement.
    Relative(RelativeOp, u32),
    CallIndirect(Register),
    JumpIndirect(Register),
    Ret,
    Ud2,
    Syscall,
    /// Tells the processor that this is a spin loop.
    Pause,
}
