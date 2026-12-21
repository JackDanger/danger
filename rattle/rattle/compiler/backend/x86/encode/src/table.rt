// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The opcode of each instruction, and its form.

ghost {
  from Rattle.parts.specs.Table use
    Fit, FitImm, FitOp, FitRel, FitWhole, across, alu_digit, bit_opcode, broadcast_opcode,
    cond_code, convert, doubled, extend, float_arith, float_opcode, grow_step, jump, long_parts,
    mix_parts, op_parts, parts_of, shift_digit, swap, sync_load, synced, ucomis, unary, vector,
    vector_parts, wide_digit
};
ghost { from Rattle.x64.types use Op-Type as Op };

use crate::forms::{
    alone, any_digit, any_width, bits8, bits32, fits8, from_byte, in_opcode, is_wide, locked,
    memory, plain_form, prefixed, register, scalar, sized, vector, with_imm,
};
use crate::{bits, coding, lanes};
use machine::{Float, FloatUn, Reg, Size, Vreg, Width};
use parts::{Operands, Parts, Prefix, Trailer};
use x64::{
    AluOp, BitOp, Coding, Cond, FloatOp, Imm, Inst, Lane, Long, Mem, Mix, Narrow, Op, Rel, Rm,
    ShiftOp, SyncOp, UnaryOp, Whole, WideOp, Xm,
};
use x64_support::{changes_size, to_doubles};

fn alu_digit(op: AluOp) -> u16
    ensures { result ≡ alu_digit op }
{
    match op {
        AluOp::Add => 0,
        AluOp::Or => 1,
        AluOp::And => 4,
        AluOp::Sub => 5,
        AluOp::Xor => 6,
        AluOp::Cmp => 7,
        AluOp::Adc => 2,
        AluOp::Sbb => 3,
    }
}

/// `bswap` names its register in the opcode.
fn swap(w: Width, dst: Rm) -> Parts
    ensures { result ≡ swap w dst }
{
    let Rm::Reg { reg } = dst else {
        return lanes::missing();
    };
    match w {
        Width::W8 | Width::W16 => lanes::missing(),
        Width::W32 => in_opcode(0x0FC8, false, reg, Trailer::None),
        Width::W64 => in_opcode(0x0FC8, true, reg, Trailer::None),
    }
}

fn unary(op: UnaryOp, w: Width, dst: Rm) -> Parts
    ensures { result ≡ unary op w dst }
{
    match op {
        UnaryOp::Not => any_digit(0xF6, w, 2, dst, Trailer::None),
        UnaryOp::Neg => any_digit(0xF6, w, 3, dst, Trailer::None),
        UnaryOp::Swap => swap(w, dst),
        UnaryOp::Inc => any_digit(0xFE, w, 0, dst, Trailer::None),
        UnaryOp::Dec => any_digit(0xFE, w, 1, dst, Trailer::None),
    }
}

fn shift_digit(op: ShiftOp) -> u32
    ensures { result ≡ shift_digit op }
{
    match op {
        ShiftOp::Rol => 0,
        ShiftOp::Shl => 4,
        ShiftOp::Shr => 5,
        ShiftOp::Sar => 7,
    }
}

fn bit_opcode(op: BitOp) -> u16
    ensures { result ≡ bit_opcode op }
{
    match op {
        BitOp::Test => 0x0FA3,
        BitOp::Set => 0x0FAB,
        BitOp::Flip => 0x0FBB,
    }
}

fn wide_digit(op: WideOp) -> u32
    ensures { result ≡ wide_digit op }
{
    match op {
        WideOp::Mul => 4,
        WideOp::Imul => 5,
        WideOp::Div => 6,
        WideOp::Idiv => 7,
    }
}

fn float_opcode(op: FloatOp) -> u16
    ensures { result ≡ float_opcode op }
{
    match op {
        FloatOp::Add => 0x0F58,
        FloatOp::Mul => 0x0F59,
        FloatOp::Sub => 0x0F5C,
        FloatOp::Div => 0x0F5E,
        FloatOp::Of { .. } => 0x0F51,
    }
}

fn float_arith(op: FloatOp, f: Float, dst: Vreg, src: Xm) -> Parts
    ensures { result ≡ float_arith op f dst (vector src) }
{
    match op {
        FloatOp::Of { op } if op != FloatUn::Sqrt => lanes::rounding(0x3A0A, op, f, dst, src),
        _ => scalar(float_opcode(op), f, false, dst.n, vector(src)),
    }
}

fn cond_code(cond: Cond) -> u16
    ensures { result ≡ cond_code cond }
{
    cond as u16
}

/// The shortest of the three moves of a constant.
fn constant(dst: Reg, value: u64) -> Parts
    ensures { result ≡ op_parts (Op.Const dst value) }
{
    if value <= 0xFFFF_FFFF {
        in_opcode(0xB8, false, dst, Trailer::Four { bits: value as u32 })
    } else if value >= 0xFFFF_FFFF_8000_0000 {
        sized(
            0xC7,
            Size::S64,
            0,
            Rm::Reg { reg: dst },
            Trailer::Four {
                bits: (value & 0xFFFF_FFFF) as u32,
            },
        )
    } else {
        in_opcode(0xB8, true, dst, Trailer::Eight { bits: value })
    }
}

/// One byte of constant where extending its sign gives the constant back.
fn alu_imm(op: AluOp, dst: Rm, imm: Imm) -> Parts
    ensures value { result ≡ op_parts (Op.AluImm op dst imm) }
    ensures imm_fits { FitImm imm }
{
    let digit = alu_digit(op) as u32;
    match imm {
        Imm::I16 { bits } if bits < 0x80 || bits >= 0xFF80 => {
            let bits = (bits & 0xFF) as u8;
            // 0x83, the form after the byte form's opcode
            any_digit(0x82, Width::W16, digit, dst, Trailer::One { bits })
        }
        Imm::I32 { bits } if bits < 0x80 || bits >= 0xFFFF_FF80 => {
            sized(
                0x83,
                Size::S32,
                digit,
                dst,
                Trailer::One {
                    bits: (bits & 0xFF) as u8,
                },
            )
        }
        Imm::I64 { value } if fits8(value) => {
            sized(
                0x83,
                Size::S64,
                digit,
                dst,
                Trailer::One {
                    bits: bits8(value as i8),
                },
            )
        }
        _ => with_imm(0x80, digit, dst, imm),
    }
}

fn imul_imm(s: Size, dst: Reg, src: Rm, imm: i32) -> Parts
    ensures { result ≡ op_parts (Op.ImulImm s dst src imm) }
{
    if fits8(imm) {
        sized(
            0x6B,
            s,
            dst.n,
            src,
            Trailer::One {
                bits: bits8(imm as i8),
            },
        )
    } else {
        sized(0x69, s, dst.n, src, Trailer::Four { bits: bits32(imm) })
    }
}

fn extend(opcode: u16, from: Narrow, wide: bool, dst: Reg, src: Rm) -> Parts
    requires { opcode < 0xffff }
    ensures { result ≡ extend opcode from wide dst src }
{
    match from {
        Narrow::N8 => from_byte(opcode, wide, dst.n, src),
        Narrow::N16 => prefixed(Prefix::Bare, opcode + 1, wide, dst.n, src),
    }
}

fn ucomis(f: Float, reg: u32, rm: Rm) -> Parts
    ensures { result ≡ ucomis f reg rm }
{
    match f {
        Float::F32 => prefixed(Prefix::Bare, 0x0F2E, false, reg, rm),
        Float::F64 => prefixed(Prefix::P66, 0x0F2E, false, reg, rm),
    }
}

/// The last byte of `vpblendvb` names the register of the mask.
fn mix(f: Mix, dst: Vreg, rm: Rm) -> Parts
    ensures { result ≡ mix_parts f dst rm }
{
    match f {
        Mix::Singles => prefixed(Prefix::P66, 0x38B8, false, dst.n, rm),
        Mix::Doubles => prefixed(Prefix::P66, 0x38B8, true, dst.n, rm),
        Mix::Tops => Parts {
            tail: Trailer::One {
                bits: (dst.n % 16 * 16) as u8,
            },
            ..prefixed(Prefix::P66, 0x3A4C, false, dst.n, rm)
        },
    }
}

/// The prefix names the source's format.
fn convert(to: Float, reg: u32, rm: Rm) -> Parts
    ensures { result ≡ convert to reg rm }
{
    match to {
        Float::F32 => scalar(0x0F5A, Float::F64, false, reg, rm),
        Float::F64 => scalar(0x0F5A, Float::F32, false, reg, rm),
    }
}

/// An operation for which `changes_size` holds has no form on memory.
fn vector_parts(by: Whole, dst: Vreg, src: Xm) -> Parts
    ensures value { result ≡ vector_parts by dst src }
    ensures fits { FitWhole by }
{
    match src {
        Xm::Mem { .. } if changes_size(by) => lanes::missing(),
        _ => lanes::whole(by, dst, src),
    }
}

fn op_parts(op: Op) -> Parts
    ensures value { result ≡ op_parts op }
    ensures op_fits { FitOp op }
{
    let mut parts = lanes::missing();
    find_op_parts(&op, &mut parts);
    parts
}

/// The parts of an operation, without VEX.
#[inline(always)]
fn find_op_parts(op: &Op, parts: &mut Parts)
    ensures value { parts.new ≡ op_parts op.now }
    ensures op_fits { FitOp op.now }
{
    *parts = match *op {
        Op::Mov { s, dst, src } => sized(0x8B, s, dst.n, src, Trailer::None),
        Op::Const { dst, value } => constant(dst, value),
        Op::Store { w, dst, src } => any_width(0x88, w, src.n, memory(dst), Trailer::None),
        Op::StoreImm { dst, imm } => with_imm(0xC6, 0, memory(dst), imm),
        Op::Movzx { from, dst, src } => extend(0x0FB6, from, false, dst, src),
        Op::Movsx { from, to, dst, src } => extend(0x0FBE, from, is_wide(to), dst, src),
        Op::Movsxd { dst, src } => sized(0x63, Size::S64, dst.n, src, Trailer::None),
        Op::Lea { s, dst, src } => sized(0x8D, s, dst.n, memory(src), Trailer::None),
        Op::Alu { op, w, dst, src } => {
            any_width(8 * alu_digit(op) + 2, w, dst.n, src, Trailer::None)
        }
        Op::AluTo { op, w, dst, src } => any_width(8 * alu_digit(op), w, src.n, dst, Trailer::None),
        Op::AluImm { op, dst, imm } => alu_imm(op, dst, imm),
        Op::Test { w, a, b } => any_width(0x84, w, b.n, a, Trailer::None),
        Op::Unary { op, w, dst } => unary(op, w, dst),
        Op::Shift { op, s, dst, count } => {
            sized(0xC1, s, shift_digit(op), dst, Trailer::One { bits: count })
        }
        Op::ShiftCl { op, s, dst } => sized(0xD3, s, shift_digit(op), dst, Trailer::None),
        Op::Imul { s, dst, src } => sized(0x0FAF, s, dst.n, src, Trailer::None),
        Op::ImulImm { s, dst, src, imm } => imul_imm(s, dst, src, imm),
        Op::Wide { op, s, src } => sized(0xF7, s, wide_digit(op), src, Trailer::None),
        Op::Cdq { s } => Parts {
            prefix: Prefix::Bare,
            force_rex: false,
            rex_w: is_wide(s),
            opcode: 0x99,
            operands: Operands::None,
            tail: Trailer::None,
        },
        Op::Bits { op, s, dst, src } => bits::bits(op, s, dst, src),
        Op::Three {
            op,
            s,
            dst,
            src,
            by,
        } => bits::three(op, s, dst, src, by),
        Op::Rorx { s, dst, src, count } => bits::rorx(s, dst, src, count),
        Op::Mulx { s, high, low, src } => bits::vex(Prefix::PF2, 0xC2F6, s, high.n, low.n, src),
        Op::Set { cond, dst } => from_byte(0x0F90 + cond_code(cond), false, 0, dst),
        Op::Cmov { cond, s, dst, src } => {
            sized(0x0F40 + cond_code(cond), s, dst.n, src, Trailer::None)
        }
        Op::FloatLoad { f, dst, src } => scalar(0x0F10, f, false, dst.n, memory(src)),
        Op::FloatStore { f, dst, src } => scalar(0x0F11, f, false, src.n, memory(dst)),
        Op::Movaps { dst, src } => plain_form(0x0F28, dst.n, register(src)),
        Op::VecLoad { dst, src } => plain_form(0x0F10, dst.n, memory(src)),
        Op::VecStore { dst, src } => plain_form(0x0F11, src.n, memory(dst)),
        Op::ToXmm { s, dst, src } => {
            prefixed(Prefix::P66, 0x0F6E, is_wide(s), dst.n, Rm::Reg { reg: src })
        }
        Op::FromXmm { s, dst, src } => {
            prefixed(Prefix::P66, 0x0F7E, is_wide(s), src.n, Rm::Reg { reg: dst })
        }
        Op::FloatArith {
            op,
            f,
            dst,
            src,
            ..
        } => float_arith(op, f, dst, src),
        Op::Fma { f, dst, src, .. } => {
            prefixed(Prefix::P66, 0x38B9, f == Float::F64, dst.n, vector(src))
        }
        Op::MixLanes { f, dst, src, .. } => mix(f, dst, vector(src)),
        Op::Ucomis { f, a, b } => ucomis(f, a.n, vector(b)),
        Op::IntToFloat { f, s, dst, src, .. } => scalar(0x0F2A, f, is_wide(s), dst.n, src),
        Op::FloatToInt { f, s, dst, src } => scalar(0x0F2C, f, is_wide(s), dst.n, vector(src)),
        Op::FloatToFloat { to, dst, src, .. } => convert(to, dst.n, vector(src)),
        Op::Vector { by, dst, src, .. } => vector_parts(by, dst, src),
        Op::ShiftLanes {
            op,
            w,
            src,
            count,
            ..
        } => lanes::shift_lanes(op, w, src, count),
        Op::Pshufd { dst, src, order } => lanes::between(
            Prefix::P66,
            0x0F70,
            dst.n,
            src,
            Trailer::One { bits: order },
        ),
        Op::Signs { w, dst, src } => lanes::signs(w, dst, src),
        Op::TestImm { a, imm } => with_imm(0xF6, 0, a, imm),
        Op::Bit { op, s, dst, at } => {
            sized(bit_opcode(op), s, at.n, Rm::Reg { reg: dst }, Trailer::None)
        }
        Op::Prefetch { at } => prefixed(Prefix::Bare, 0x0F18, false, 1, memory(at)),
        Op::Long { .. } => lanes::missing(),
    };
}

/// The same operation on 128 bits, with VEX.L set.
fn doubled(op: Op) -> Parts
    ensures { result ≡ doubled op }
{
    coding::vex(op, true, op_parts(op))
}

/// The parts of an instruction on 256 bits that `doubled` cannot make from an `Op`.
fn across(opcode: u16, wide: bool, reg: Vreg, second: u32, rm: Rm, tail: Trailer) -> Parts
    ensures { result ≡ across opcode wide reg second rm tail }
{
    Parts {
        prefix: Prefix::P66,
        force_rex: false,
        rex_w: wide,
        opcode,
        operands: Operands::Vex {
            reg: reg.n,
            second,
            long: true,
            rm,
        },
        tail,
    }
}

/// How far after `vpmovsxbw` or `vpmovzxbw` the opcode of a widening lies, or 0.
fn grow_step(from: Width, to: Width) -> u16
    ensures { result ≡ grow_step from to }
{
    match from {
        Width::W8 => match to {
            Width::W32 => 1,
            _ => 0,
        },
        Width::W16 => match to {
            Width::W64 => 4,
            _ => 0,
        },
        _ => 0,
    }
}

fn broadcast_opcode(w: Width) -> u16
    ensures { result ≡ broadcast_opcode w }
{
    match w {
        Width::W8 => 0xC278,
        Width::W16 => 0xC279,
        Width::W32 => 0xC258,
        Width::W64 => 0xC259,
    }
}

fn long_parts(op: Long) -> Parts
    ensures { result ≡ long_parts op }
{
    match op {
        Long::Vector { by, .. } if changes_size(by) => lanes::missing(),
        Long::Vector {
            by,
            dst,
            first,
            src,
        } => doubled(Op::Vector {
            by,
            dst,
            first,
            src,
        }),
        Long::Load { dst, src } => doubled(Op::VecLoad { dst, src }),
        Long::Store { dst, src } => doubled(Op::VecStore { dst, src }),
        Long::Move { dst, src } => doubled(Op::Movaps { dst, src }),
        Long::Shift {
            op,
            w,
            dst,
            src,
            count,
        } => doubled(Op::ShiftLanes {
            op,
            w,
            dst,
            src,
            count,
        }),
        Long::Pshufd { dst, src, order } => doubled(Op::Pshufd { dst, src, order }),
        Long::Insert {
            dst,
            first,
            src,
            high,
        } => {
            let tail = Trailer::One { bits: high as u8 };
            across(0xC338, false, dst, first.n, register(src), tail)
        }
        Long::Extract { dst, src } => across(
            0xC339,
            false,
            src,
            0,
            register(dst),
            Trailer::One { bits: 1 },
        ),
        Long::Signs { w, dst, src } => doubled(Op::Signs { w, dst, src }),
        Long::Mix { f, dst, first, src } => doubled(Op::MixLanes { f, dst, first, src }),
        Long::Vpermq { dst, src, order } => {
            across(
                0xC300,
                true,
                dst,
                0,
                register(src),
                Trailer::One { bits: order },
            )
        }
        Long::WidenFloats { ints, dst, src } => doubled(Op::Vector {
            by: Whole::Packed {
                op: to_doubles(ints),
            },
            dst,
            first: dst,
            src,
        }),
        Long::Widen {
            signed,
            from,
            dst,
            src,
        } => {
            let first = if signed { 0xC220 } else { 0xC230 };
            match from {
                Width::W8 => across(first, false, dst, 0, vector(src), Trailer::None),
                Width::W16 => across(first + 3, false, dst, 0, vector(src), Trailer::None),
                Width::W32 => across(first + 5, false, dst, 0, vector(src), Trailer::None),
                Width::W64 => lanes::missing(),
            }
        }
        Long::Grow {
            signed,
            from,
            to,
            dst,
            src,
        } => {
            let first = if signed { 0xC220 } else { 0xC230 };
            let step = grow_step(from, to);
            if step == 0 {
                return lanes::missing();
            }
            across(first + step, false, dst, 0, register(src), Trailer::None)
        }
        Long::Broadcast { w, dst, src } => match src {
            Lane::Xmm { xmm } => {
                across(
                    broadcast_opcode(w),
                    false,
                    dst,
                    0,
                    register(xmm),
                    Trailer::None,
                )
            }
            Lane::Mem { mem } => {
                across(
                    broadcast_opcode(w),
                    false,
                    dst,
                    0,
                    memory(mem),
                    Trailer::None,
                )
            }
        },
    }
}

fn jump(short: u16, near: u16, to: Rel) -> Parts
    ensures value { result ≡ jump short near to }
    ensures rel_fits { FitRel to }
{
    match to {
        Rel::Short { by } => alone(short, Trailer::One { bits: bits8(by) }),
        Rel::Near { by } => alone(near, Trailer::Four { bits: bits32(by) }),
    }
}

fn sync_load(w: Width, reg: u32, rm: Rm) -> Parts
    ensures { result ≡ sync_load w reg rm }
{
    match w {
        Width::W8 => prefixed(Prefix::Bare, 0x0FB6, false, reg, rm),
        Width::W16 => prefixed(Prefix::Bare, 0x0FB7, false, reg, rm),
        Width::W32 => prefixed(Prefix::Bare, 0x8B, false, reg, rm),
        Width::W64 => prefixed(Prefix::Bare, 0x8B, true, reg, rm),
    }
}

fn synced(op: SyncOp, w: Width, mem: Mem, reg: Reg) -> Parts
    ensures { result ≡ synced op w mem reg }
{
    let rm = Rm::Mem { mem };
    match op {
        SyncOp::Load => sync_load(w, reg.n, rm),
        SyncOp::Swap => any_width(0x86, w, reg.n, rm, Trailer::None),
        SyncOp::Add => locked(0x0FC0, w, reg.n, rm),
        SyncOp::CompareSwap => locked(0x0FB0, w, reg.n, rm),
    }
}

pub fn parts_of(inst: Inst) -> Parts
    ensures value { result ≡ parts_of inst }
    ensures fits { Fit inst }
{
    match inst {
        Inst::Op { coding, op } => match coding {
            Coding::Plain => coding::plain(op, op_parts(op)),
            Coding::Vex => match op {
                Op::Long { op } => long_parts(op),
                _ => coding::vex(op, false, op_parts(op)),
            },
        },
        Inst::Jmp { to } => jump(0xEB, 0xE9, to),
        Inst::Jcc { cond, to } => jump(0x70 + cond_code(cond), 0x0F80 + cond_code(cond), to),
        Inst::JmpTo { target } => plain_form(0xFF, 4, Rm::Reg { reg: target }),
        Inst::Call { by } => alone(0xE8, Trailer::Four { bits: bits32(by) }),
        Inst::CallTo { target } => plain_form(0xFF, 2, Rm::Reg { reg: target }),
        Inst::Ret => alone(0xC3, Trailer::None),
        Inst::LeaRip { dst, disp } => Parts {
            prefix: Prefix::Bare,
            force_rex: false,
            rex_w: true,
            opcode: 0x8D,
            operands: Operands::Rip { reg: dst.n },
            tail: Trailer::Four { bits: bits32(disp) },
        },
        Inst::Vzeroupper => Parts {
            operands: Operands::VexAlone,
            ..alone(0xC177, Trailer::None)
        },
        Inst::Ud2 => alone(0x0F0B, Trailer::None),
        Inst::Pause => Parts {
            prefix: Prefix::PF3,
            ..alone(0x90, Trailer::None)
        },
        Inst::Sync { op, w, mem, reg } => synced(op, w, mem, reg),
        Inst::Push { src } => in_opcode(0x50, false, src, Trailer::None),
        Inst::Pop { dst } => in_opcode(0x58, false, dst, Trailer::None),
    }
}

/// The same. This fills `parts` in place, with no copy.
pub fn find_parts(inst: &Inst, parts: &mut Parts)
    ensures value { parts.new ≡ parts_of inst.now }
    ensures fits { Fit inst.now }
{
    if let Inst::Op {
        coding: Coding::Plain,
        op,
    } = inst
    {
        if coding::is_plain(op) {
            find_op_parts(op, parts);
            return;
        }
    }
    *parts = parts_of(*inst);
}
