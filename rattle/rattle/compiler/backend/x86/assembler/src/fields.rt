// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The numbers that go in an instruction's fields.

ghost { use Rattle.assembler.specs.Encoding as spec };

use crate::instruction::{AluOp, Condition, Precision, Register, Rounding, ShiftOp, Xmm};

/// No REX prefix, unless a register needs one.
pub const NO_REX: u8 = 0;

pub const REX: u8 = 0x40;

/// The REX prefix for 64-bit operands.
pub const REX_W: u8 = 0x48;

#[inline(always)]
pub fn modrm(mode: u8, reg: u8, rm: u8) -> u8
    requires { mode < 4 }
    ensures { result ≡ spec.modrm mode reg rm }
{
    mode * 64 + reg % 8 * 8 + rm % 8
}

#[inline(always)]
pub fn number(r: Register) -> u8
    ensures value { result ≡ spec.number r }
    ensures range { result < 16 }
{
    r as u8
}

#[inline(always)]
pub fn xmm_number(x: Xmm) -> u8
    ensures value { result ≡ spec.xmm_number x }
    ensures range { result < 8 }
{
    x as u8
}

#[inline(always)]
pub fn byte_rex(r: Register) -> u8
    ensures value { result ≡ spec.byte_rex r }
    ensures range { result ≤ 0x48 }
{
    if number(r) >= 4 { REX } else { NO_REX }
}

#[inline(always)]
pub fn alu_code(op: AluOp) -> u8
    ensures value { result ≡ spec.alu_code op }
    ensures range { result < 8 }
{
    op as u8
}

#[inline(always)]
pub fn alu_opcode(op: AluOp) -> u16
    ensures { result ≡ spec.alu_opcode op }
{
    8 * alu_code(op) as u16 + 3
}

#[inline(always)]
pub fn shift_code(op: ShiftOp) -> u8
    ensures value { result ≡ spec.shift_code op }
    ensures range { result < 8 }
{
    op as u8
}

#[inline(always)]
pub fn condition_code(condition: Condition) -> u16
    ensures value { result ≡ spec.condition_code condition }
    ensures range { result < 16 }
{
    condition as u16
}

#[inline(always)]
pub fn rounding_code(rounding: Rounding) -> u8
    ensures { result ≡ spec.rounding_code rounding }
{
    8 + rounding as u8
}

#[inline(always)]
pub fn round_opcode(precision: Precision) -> u8
    ensures { result ≡ spec.round_opcode precision }
{
    match precision {
        Precision::Single => 0x0A,
        Precision::Double => 0x0B,
    }
}

#[inline(always)]
pub fn float_prefix(precision: Precision) -> u8
    ensures { result ≡ spec.float_prefix precision }
{
    match precision {
        Precision::Single => 0xF3,
        Precision::Double => 0xF2,
    }
}

#[inline(always)]
pub fn float_rex(precision: Precision) -> u8
    ensures value { result ≡ spec.float_rex precision }
    ensures range { result ≤ 0x48 }
{
    match precision {
        Precision::Single => NO_REX,
        Precision::Double => REX_W,
    }
}

#[inline(always)]
pub fn other(precision: Precision) -> Precision
    ensures { result ≡ spec.other precision }
{
    match precision {
        Precision::Single => Precision::Double,
        Precision::Double => Precision::Single,
    }
}

#[inline(always)]
pub fn low_bits(n: i32) -> u32
    ensures { result ≡ spec.low_bits n }
{
    n.cast_unsigned()
}

#[inline(always)]
pub fn is_short(pattern: u32) -> bool
    ensures { result ≡ spec.is_short pattern }
{
    pattern < 128 || pattern >= 0xFFFF_FF80
}

#[inline(always)]
pub fn sign_extended(n: i32) -> u64
    ensures { result ≡ spec.sign_extended n }
{
    let low = low_bits(n) as u64;
    if low < 1 << 31 {
        low
    } else {
        low + 0xFFFF_FFFF_0000_0000
    }
}

pub fn vex_byte(precision: Precision, x: Xmm) -> u8
    ensures { result ≡ spec.vex_byte precision x }
{
    let register = (15 - xmm_number(x)) * 8;

    match precision {
        Precision::Single => register + 0x01,
        Precision::Double => register + 0x81,
    }
}
