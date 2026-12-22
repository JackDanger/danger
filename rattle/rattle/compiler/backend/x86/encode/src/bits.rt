// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The opcodes of the counts of bits, BMI1 and BMI2.

ghost { from Rattle.parts.specs.Table use bits, rorx, three, vex };

use crate::forms::{is_wide, prefixed};
use machine::{Reg, Size};
use parts::{Operands, Parts, Prefix, Trailer};
use x64::{BitsOp, Rm, ThreeOp};

/// A form under VEX.
pub fn vex(prefix: Prefix, opcode: u16, s: Size, reg: u32, second: u32, rm: Rm) -> Parts
    ensures { result ≡ vex prefix opcode s reg second rm }
{
    Parts {
        prefix,
        force_rex: false,
        rex_w: is_wide(s),
        opcode,
        operands: Operands::Vex {
            reg,
            second,
            long: false,
            rm,
        },
        tail: Trailer::None,
    }
}

pub fn bits(op: BitsOp, s: Size, dst: Reg, src: Rm) -> Parts
    ensures { result ≡ bits op s dst src }
{
    match op {
        BitsOp::Popcnt => prefixed(Prefix::PF3, 0x0FB8, is_wide(s), dst.n, src),
        BitsOp::Lzcnt => prefixed(Prefix::PF3, 0x0FBD, is_wide(s), dst.n, src),
        BitsOp::Tzcnt => prefixed(Prefix::PF3, 0x0FBC, is_wide(s), dst.n, src),
        BitsOp::Blsi => vex(Prefix::Bare, 0xC2F3, s, 3, dst.n, src),
        BitsOp::Blsr => vex(Prefix::Bare, 0xC2F3, s, 1, dst.n, src),
    }
}

pub fn three(op: ThreeOp, s: Size, dst: Reg, src: Rm, by: Reg) -> Parts
    ensures { result ≡ three op s dst src by }
{
    match op {
        ThreeOp::Andn => vex(Prefix::Bare, 0xC2F2, s, dst.n, by.n, src),
        ThreeOp::Pdep => vex(Prefix::PF2, 0xC2F5, s, dst.n, by.n, src),
        ThreeOp::Pext => vex(Prefix::PF3, 0xC2F5, s, dst.n, by.n, src),
        ThreeOp::Shlx => vex(Prefix::P66, 0xC2F7, s, dst.n, by.n, src),
        ThreeOp::Shrx => vex(Prefix::PF2, 0xC2F7, s, dst.n, by.n, src),
        ThreeOp::Sarx => vex(Prefix::PF3, 0xC2F7, s, dst.n, by.n, src),
    }
}

pub fn rorx(s: Size, dst: Reg, src: Rm, count: u8) -> Parts
    ensures { result ≡ rorx s dst src count }
{
    Parts {
        tail: Trailer::One { bits: count },
        ..vex(Prefix::PF2, 0xC3F0, s, dst.n, 0, src)
    }
}
