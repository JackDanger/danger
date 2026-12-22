// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operand forms: each makes the parts of every instruction of its shape.

ghost { from Rattle.parts.specs.Lay use fits8 };
ghost {
  from Rattle.parts.specs.Table use
    FitImm, alone, any_digit, any_width, at_width, from_byte, in_opcode, is_wide, lock_prefix,
    locked, needs_rex, prefixed, scalar, sized, vector, with_imm
};
ghost { from Rattle.parts.types use Prefix };
ghost { from Rattle.x64.types use Rm };
ghost { from RattleLemmas.Widths use of_ℤ as of_z, w32, w8 };

use machine::{Float, Reg, Size, Vreg, Width};
use parts::{Operands, Parts, Prefix, Trailer};
use x64::{Imm, Mem, Rm, Xm};

/// The two's complement bits. A cast of a negative number is undefined.
pub fn bits8(x: i8) -> u8
    ensures { result ≡ of_z w8 x }
{
    if x >= 0 { x as u8 } else { !((-1 - x) as u8) }
}

pub fn bits32(x: i32) -> u32
    ensures { result ≡ of_z w32 x }
{
    if x >= 0 { x as u32 } else { !((-1 - x) as u32) }
}

pub fn fits8(x: i32) -> bool
    ensures { result ≡ fits8 x }
{
    -128 <= x && x <= 127
}

pub fn is_wide(s: Size) -> bool
    ensures { result ≡ is_wide s }
{
    match s {
        Size::S32 => false,
        Size::S64 => true,
    }
}

pub fn memory(mem: Mem) -> Rm
    ensures { result ≡ Rm.Mem mem }
{
    Rm::Mem { mem }
}

/// ModRM numbers vector registers as it numbers general ones.
pub fn register(xmm: Vreg) -> Rm
    ensures { result ≡ Rm.Reg (record { n = xmm.n }) }
{
    Rm::Reg {
        reg: Reg { n: xmm.n },
    }
}

pub fn vector(xm: Xm) -> Rm
    ensures { result ≡ vector xm }
{
    match xm {
        Xm::Xmm { xmm } => register(xmm),
        Xm::Mem { mem } => memory(mem),
    }
}

/// An opcode and a constant.
pub fn alone(opcode: u16, tail: Trailer) -> Parts
    ensures { result ≡ alone opcode tail }
{
    Parts {
        prefix: Prefix::Bare,
        force_rex: false,
        rex_w: false,
        opcode,
        operands: Operands::None,
        tail,
    }
}

pub fn in_opcode(opcode: u16, wide: bool, reg: Reg, tail: Trailer) -> Parts
    ensures { result ≡ in_opcode opcode wide reg tail }
{
    Parts {
        prefix: Prefix::Bare,
        force_rex: false,
        rex_w: wide,
        opcode,
        operands: Operands::InOpcode { reg: reg.n },
        tail,
    }
}

/// A ModRM form with no constant, under a prefix.
pub fn prefixed(prefix: Prefix, opcode: u16, wide: bool, reg: u32, rm: Rm) -> Parts
    ensures { result ≡ prefixed prefix opcode wide reg rm }
{
    Parts {
        prefix,
        force_rex: false,
        rex_w: wide,
        opcode,
        operands: Operands::ModRm { reg, rm },
        tail: Trailer::None,
    }
}

pub fn plain_form(opcode: u16, reg: u32, rm: Rm) -> Parts
    ensures { result ≡ prefixed Prefix.Bare opcode false reg rm }
{
    prefixed(Prefix::Bare, opcode, false, reg, rm)
}

/// At 32 or 64 bits.
pub fn sized(opcode: u16, s: Size, reg: u32, rm: Rm, tail: Trailer) -> Parts
    ensures { result ≡ sized opcode s reg rm tail }
{
    Parts {
        prefix: Prefix::Bare,
        force_rex: false,
        rex_w: is_wide(s),
        opcode,
        operands: Operands::ModRm { reg, rm },
        tail,
    }
}

/// Whether the place, as a byte, takes a REX byte: with none, registers 4 to 7 are other bytes.
fn needs_rex(rm: Rm) -> bool
    ensures { result ≡ needs_rex rm }
{
    match rm {
        Rm::Reg { reg } => reg.n >= 4,
        Rm::Mem { .. } => false,
    }
}

/// A form whose r/m is a byte.
pub fn from_byte(opcode: u16, wide: bool, reg: u32, rm: Rm) -> Parts
    ensures { result ≡ from_byte opcode wide reg rm }
{
    Parts {
        prefix: Prefix::Bare,
        force_rex: needs_rex(rm),
        rex_w: wide,
        opcode,
        operands: Operands::ModRm { reg, rm },
        tail: Trailer::None,
    }
}

/// At any width. `opcode` is the byte form's, and the next one serves the other widths. `has_rex`
/// says that a byte register takes a REX byte.
fn at_width(opcode: u16, w: Width, has_rex: bool, reg: u32, rm: Rm, tail: Trailer) -> Parts
    requires { opcode < 0xffff }
    ensures { result ≡ at_width opcode w has_rex reg rm tail }
{
    Parts {
        prefix: if w == Width::W16 {
            Prefix::P66
        } else {
            Prefix::Bare
        },
        force_rex: (w == Width::W8) & has_rex,
        rex_w: w == Width::W64,
        opcode: if w == Width::W8 { opcode } else { opcode + 1 },
        operands: Operands::ModRm { reg, rm },
        tail,
    }
}

/// A register and r/m.
pub fn any_width(opcode: u16, w: Width, reg: u32, rm: Rm, tail: Trailer) -> Parts
    requires { opcode < 0xffff }
    ensures { result ≡ any_width opcode w reg rm tail }
{
    at_width(opcode, w, (reg >= 4) | needs_rex(rm), reg, rm, tail)
}

fn lock_prefix(w: Width) -> Prefix
    ensures { result ≡ lock_prefix w }
{
    match w {
        Width::W16 => Prefix::ShortLock,
        Width::W8 | Width::W32 | Width::W64 => Prefix::Lock,
    }
}

/// As `any_width`, under F0, which stands before the 66 of 16 bits.
pub fn locked(opcode: u16, w: Width, reg: u32, rm: Rm) -> Parts
    requires { opcode < 0xffff }
    ensures { result ≡ locked opcode w reg rm }
{
    let parts = any_width(opcode, w, reg, rm, Trailer::None);
    Parts {
        prefix: lock_prefix(w),
        force_rex: parts.force_rex,
        rex_w: parts.rex_w,
        opcode: parts.opcode,
        operands: parts.operands,
        tail: parts.tail,
    }
}

/// An opcode's digit, which names no register, and r/m.
pub fn any_digit(opcode: u16, w: Width, digit: u32, rm: Rm, tail: Trailer) -> Parts
    requires { opcode < 0xffff }
    ensures { result ≡ any_digit opcode w digit rm tail }
{
    at_width(opcode, w, needs_rex(rm), digit, rm, tail)
}

/// A constant in full, at its own width.
pub fn with_imm(opcode: u16, digit: u32, rm: Rm, imm: Imm) -> Parts
    requires { opcode < 0xffff }
    ensures value { result ≡ with_imm opcode digit rm imm }
    ensures imm_fits { FitImm imm }
{
    match imm {
        Imm::I8 { bits } => any_digit(opcode, Width::W8, digit, rm, Trailer::One { bits }),
        Imm::I16 { bits } => any_digit(opcode, Width::W16, digit, rm, Trailer::Two { bits }),
        Imm::I32 { bits } => any_digit(opcode, Width::W32, digit, rm, Trailer::Four { bits }),
        Imm::I64 { value } => any_digit(
            opcode,
            Width::W64,
            digit,
            rm,
            Trailer::Four {
                bits: bits32(value),
            },
        ),
    }
}

/// An `ss` or `sd` form.
pub fn scalar(opcode: u16, f: Float, wide: bool, reg: u32, rm: Rm) -> Parts
    ensures { result ≡ scalar opcode f wide reg rm }
{
    match f {
        Float::F32 => prefixed(Prefix::PF3, opcode, wide, reg, rm),
        Float::F64 => prefixed(Prefix::PF2, opcode, wide, reg, rm),
    }
}
