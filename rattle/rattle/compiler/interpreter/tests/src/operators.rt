// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators at their edges.

use crate::build::*;
use interpreter::Fault::*;
use interpreter::{Fault, Options, Outcome};
use mir::Mode::*;
use mir::UnaryOp::*;
use mir::{BinaryOp, Format, IntTy, Rounding, Rvalue, Ty, UnaryOp};

const I8: Ty = Ty::Int(IntTy::I8);

const F32: Ty = Ty::Float(Format::Binary32);

const F64: Ty = Ty::Float(Format::Binary64);

const MAYBE: Ty = Ty::MaybeNan(Format::Binary32);

const SHL: BinaryOp = BinaryOp::Shl(Strict);

const SHR: BinaryOp = BinaryOp::Shr(Strict);

const MIN: BinaryOp = BinaryOp::Min(Strict);

const MAX: BinaryOp = BinaryOp::Max(Strict);

const MINIMUM: BinaryOp = BinaryOp::Minimum(Strict);

const MAXIMUM: BinaryOp = BinaryOp::Maximum(Strict);

const ONE: u64 = 0x3f80_0000;

const INFINITY: u64 = 0x7f80_0000;

const MINUS_ZERO: u64 = 0x8000_0000;

/// This one is signaling.
const NAN: u64 = 0x7f80_0001;

const A_TENTH: u64 = 0x3fb9_9999_9999_999a;

/// A result's bits, or why there is none.
type Expected = Result<u64, Fault>;

fn check(ty: Ty, rvalue: Rvalue<'_>, expected: Expected) {
    let mut f = Code::new("main", ty);
    let value = f.bind(ty, rvalue);
    f.returns(value);

    let run = link(vec![f]).run(id("main"), &[], &Options::new());
    let outcome = match expected {
        Ok(bits) => Outcome::Returned(bits as u128),
        Err(fault) => Outcome::Faulted(fault),
    };
    assert_eq!(run.outcome(), outcome);
}

const ARITHMETIC: [(BinaryOp, Ty, u64, u64, Expected); 40] = [
    (ADD, U8, 254, 1, Ok(255)),
    (ADD, U8, 255, 1, Err(Overflow)),
    (SUB, U32, 0, 1, Err(Overflow)),
    (SUB, I8, 0xff, 127, Ok(0x80)),
    (MUL, U64, 1 << 32, 1 << 32, Err(Overflow)),
    (MUL, I8, 0xfd, 0xfc, Ok(12)),
    (DIV, I8, 0xf9, 2, Ok(0xfd)),
    (REM, I8, 0xf9, 2, Ok(0xff)),
    (DIV, U8, 1, 0, Err(DivisionByZero)),
    (REM, U8, 1, 0, Err(DivisionByZero)),
    (DIV, I8, 0x80, 0xff, Err(Overflow)),
    (REM, I8, 0x80, 0xff, Err(Overflow)),
    (BinaryOp::Add(Wrapping), U8, 200, 100, Ok(44)),
    (BinaryOp::Sub(Wrapping), U8, 0, 1, Ok(255)),
    (BinaryOp::Mul(Wrapping), I8, 100, 2, Ok(0xc8)),
    (BinaryOp::BitAnd, I8, 0xfe, 7, Ok(6)),
    (BinaryOp::BitOr, I8, 0xf8, 11, Ok(0xfb)),
    (BinaryOp::BitXor, I8, 0xff, 5, Ok(0xfa)),
    (SHL, U8, 129, 1, Ok(2)),
    (SHL, I8, 1, 7, Ok(0x80)),
    (SHR, I8, 0xf9, 1, Ok(0xfc)),
    (SHR, U8, 1, 8, Err(ShiftOutOfRange)),
    (SHL, I8, 1, 0xff, Err(ShiftOutOfRange)),
    (BinaryOp::Sub(Saturating), I8, 0x9c, 100, Ok(0x80)),
    (BinaryOp::Rem(Wrapping), I8, 0x80, 0xff, Ok(0)),
    (MAX, I8, 0xff, 1, Ok(1)),
    (BinaryOp::RotateLeft, I8, 0x81, 0xff, Ok(0xc0)),
    (
        BinaryOp::BitDeposit,
        U8,
        0b101,
        0b1101_0000,
        Ok(0b1001_0000),
    ),
    (
        BinaryOp::BitExtract,
        U8,
        0b1011_0000,
        0b1101_0000,
        Ok(0b101),
    ),
    (BinaryOp::CarrylessMul, U8, 0b11, 0b11, Ok(0b101)),
    (MIN, F32, NAN, ONE, Ok(ONE)),
    (MIN, F32, 0, MINUS_ZERO, Ok(0)),
    (MINIMUM, F32, 0, MINUS_ZERO, Ok(MINUS_ZERO)),
    (MAXIMUM, F32, ONE, NAN, Err(NanResult)),
    (DIV, F32, ONE, 0, Ok(INFINITY)),
    (DIV, F32, 0, 0, Err(NanResult)),
    (ADD, F32, ONE, NAN, Err(NanResult)),
    (BinaryOp::CopySign, F32, NAN, MINUS_ZERO, Ok(0xff80_0001)),
    (BinaryOp::CopySign, MAYBE, ONE, ONE, Err(InvalidOperands)),
    (BinaryOp::Add(Wrapping), F32, ONE, ONE, Err(InvalidOperands)),
];

#[test]
fn arithmetic() {
    for (op, ty, left, right, expected) in ARITHMETIC {
        check(
            ty,
            Rvalue::Binary(op, ty, constant(ty, left), constant(ty, right)),
            expected,
        );
    }
}

const COMPARISONS: [(BinaryOp, Ty, u64, u64, bool); 11] = [
    (BinaryOp::Eq, I8, 0xff, 1, false),
    (BinaryOp::Ne, U8, 1, 1, false),
    (BinaryOp::Lt, I8, 0xff, 0, true),
    (BinaryOp::Lt, I8, 0xfe, 0xff, true),
    (BinaryOp::Le, U8, 1, 1, true),
    (BinaryOp::Gt, U8, 3, 3, false),
    (BinaryOp::Ge, U8, 2, 3, false),
    (BinaryOp::Lt, Ty::Bool, 0, 1, true),
    (BinaryOp::Eq, F32, 0, MINUS_ZERO, true),
    (BinaryOp::Ge, F32, NAN, ONE, false),
    (BinaryOp::Ne, MAYBE, NAN, NAN, true),
];

#[test]
fn comparisons() {
    for (op, ty, left, right, holds) in COMPARISONS {
        check(
            Ty::Bool,
            Rvalue::Binary(op, ty, constant(ty, left), constant(ty, right)),
            Ok(holds as u64),
        );
    }
}

#[test]
fn only_a_shift_mixes_widths() {
    let (byte, single) = (constant(U8, 1), constant(F32, ONE));
    check(U8, Rvalue::Binary(SHL, U8, byte, long(1)), Ok(2));
    check(
        U8,
        Rvalue::Binary(ADD, U8, byte, long(1)),
        Err(InvalidOperands),
    );
    check(
        F32,
        Rvalue::Binary(ADD, F32, single, constant(F64, 0)),
        Err(InvalidOperands),
    );
}

const UNARY: [(UnaryOp, Ty, u64, Ty, Expected); 11] = [
    (Neg, I8, 0x80, I8, Err(Overflow)),
    (Not, I8, 5, I8, Ok(0xfa)),
    (Neg, F32, NAN, F32, Ok(0xff80_0001)),
    (Abs(Strict), F32, MINUS_ZERO, F32, Ok(0)),
    (IsNan, MAYBE, NAN, Ty::Bool, Ok(1)),
    (IsNan, F32, INFINITY, Ty::Bool, Ok(0)),
    (Canonical, MAYBE, NAN, F32, Ok(0x7fc0_0000)),
    (Sqrt(Strict), F32, 0x4080_0000, F32, Ok(0x4000_0000)),
    (Sqrt(Strict), F32, 0xbf80_0000, F32, Err(NanResult)),
    (
        ToWhole(Strict, Rounding::TiesEven),
        F32,
        0x3f00_0000,
        F32,
        Ok(0),
    ),
    (
        ToWhole(Strict, Rounding::TiesAway),
        F32,
        0x3f00_0000,
        F32,
        Ok(ONE),
    ),
];

#[test]
fn unary_operators() {
    for (op, from, bits, to, expected) in UNARY {
        check(to, Rvalue::Unary(op, from, constant(from, bits)), expected);
    }
}

/// With `x = 1 + 2^-12`, `x * x + 2^-60` is just above a tie. In an `f64` it would round to the tie.
#[test]
fn mul_add_rounds_once() {
    let (x, tiny) = (constant(F32, 0x3f80_0800), constant(F32, 0x2180_0000));
    check(
        F32,
        Rvalue::MulAdd(Strict, F32, x, x, tiny),
        Ok(0x3f80_1001),
    );
}

#[derive(Clone, Copy)]
enum Cast {
    Exact,
    Truncating,
    Saturating,
    Rounding,
    Bits,
}

const CASTS: [(Cast, Ty, u64, Ty, Expected); 26] = [
    (Cast::Exact, I8, 0xff, Ty::Isize, Ok(u64::MAX)),
    (Cast::Exact, I8, 0xff, U8, Err(LossyCast)),
    (Cast::Exact, Ty::Bool, 1, I8, Ok(1)),
    (Cast::Exact, U32, 1 << 24, F32, Ok(0x4b80_0000)),
    (Cast::Exact, U32, 1 << 25, F32, Err(LossyCast)),
    (Cast::Exact, F32, 0xc300_0000, I8, Ok(0x80)),
    (Cast::Exact, F32, 0x3fc0_0000, U8, Err(LossyCast)),
    (Cast::Exact, F32, MINUS_ZERO, U8, Err(LossyCast)),
    (Cast::Exact, F32, NAN, F64, Err(LossyCast)),
    (Cast::Exact, F32, 1, F64, Ok(0x36a0 << 48)),
    (Cast::Exact, F64, 0x7ff0 << 48, F32, Ok(INFINITY)),
    (Cast::Exact, F64, A_TENTH, F32, Err(LossyCast)),
    (Cast::Truncating, U16, 0xfffe, U8, Ok(0xfe)),
    (Cast::Truncating, I8, 0xff, U16, Ok(0xffff)),
    (Cast::Truncating, F32, 0xbfc0_0000, I8, Ok(0xff)),
    (Cast::Truncating, F32, 0xbf00_0000, U8, Ok(0)),
    (Cast::Truncating, F32, INFINITY, U64, Err(Overflow)),
    (Cast::Truncating, F32, NAN, U8, Err(Overflow)),
    (Cast::Saturating, F32, INFINITY, U8, Ok(255)),
    (Cast::Saturating, MAYBE, NAN, I8, Ok(0)),
    (Cast::Rounding, F64, A_TENTH, F32, Ok(0x3dcc_cccd)),
    (Cast::Rounding, U32, (1 << 24) + 1, F32, Ok(0x4b80_0000)),
    (
        Cast::Rounding,
        U64,
        (1 << 60) + (1 << 36) + 1,
        F32,
        Ok(0x5d80_0001),
    ),
    (Cast::Rounding, MAYBE, NAN, F32, Err(NanResult)),
    (Cast::Bits, U32, NAN, F32, Ok(NAN)),
    (Cast::Bits, MAYBE, 0, U32, Err(InvalidOperands)),
];

#[test]
fn casts() {
    for (kind, from, bits, to, expected) in CASTS {
        let source = constant(from, bits);
        let rvalue = match kind {
            Cast::Exact => Rvalue::Cast(from, to, source),
            Cast::Truncating => Rvalue::TruncatingCast(from, to, source),
            Cast::Saturating => Rvalue::SaturatingCast(from, to, source),
            Cast::Rounding => Rvalue::RoundingCast(Strict, from, to, source),
            Cast::Bits => Rvalue::BitCast(from, to, source),
        };
        check(to, rvalue, expected);
    }
}
