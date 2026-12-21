// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Additions and left shifts as `lea`, where no operand may be overwritten or where it absorbs the
//! shift or addition that made an operand. Each rule returns whether it emitted code.

ghost { from Rattle.ids.types use Class };
ghost { from Rattle.mid.types use BinOp, Inst as MidInst, Operand };
ghost { from Rattle.select_base.specs.Views use Fine, OperandOk, ReadOk, RegOk, noted_of };
ghost { from Rattle.selected.specs.Lemmas.Values use bin_of };
ghost { from Rattle.wide_low.types use Inst as LowInst };
ghost { from Rattle.x64.types use Mem-Type as Mem, Op-Type as Op };
ghost { from Rattle.x64_select.specs.At use Did, LineSelected, Ready as Ready_, frame_of };
ghost { from Rattle.x64_select.specs.Views use FactorOf, ForLines, TermIs, TermOf, scaled_mem };
ghost { from Rattle.x64_select_theory.specs.Lemmas.At use vreg };
ghost { from RattleLemmas.Tests use Passes as T, is_one_of as has_key };
ghost { from RattleLemmas.Widths use FitsSigned as SFits, of_ℤ as of_z, w32, w64 };

use crate::cx;
use crate::cx::Cx;
use machine::{Scale, Size};
use mid::{BLOCKS, BinOp, Cond, Inst, Operand, Reg, Term, Test};
use select_base::defs;
use select_base::defs::Found;
use support::word;
use x64::{Mem, Op};

/// The scale that equals a left shift by the operand.
fn scale_of(count: Operand) -> Option<Scale>
    ensures { FactorOf count result }
{
    match count {
        Operand::Imm { bits: 1 } => Some(Scale::X2),
        Operand::Imm { bits: 2 } => Some(Scale::X4),
        Operand::Imm { bits: 3 } => Some(Scale::X8),
        _ => None,
    }
}

fn scaled(index: machine::Reg, scale: Scale, disp: i32) -> Mem
    ensures { result ≡ scaled_mem index scale disp }
{
    match scale {
        Scale::X1 => Mem::Base { base: index, disp },
        Scale::X2 => Mem::Indexed {
            base: index,
            index,
            scale: Scale::X1,
            disp,
        },
        _ => Mem::Scaled { index, scale, disp },
    }
}

/// What a register holds, modulo the size of the sum, in terms of registers that have not changed
/// since.
#[derive(Drop)]
enum Addend {
    Plain,
    Scaled { index: Reg, scale: Scale },
    Offset { base: Reg, disp: i32 },
    Pair { base: Reg, index: Reg },
}

fn made_of(cx: &mut Cx, s: Size, r: Reg) -> Addend
    requires { Ready_ cx.old × RegOk cx.old r }
    ensures { Did cx.old cx.new [] × TermOf cx.old s r result }
{
    let point = cx.at;
    let Found::Def {
        inst: Inst::Bin {
            op,
            s: inner,
            lhs: Operand::Reg { reg: a },
            rhs,
            ..
        },
        at,
    } = defs::sole_def(cx, r, point)
    else {
        return Addend::Plain;
    };
    let wide_enough = inner == s || inner == Size::S64;
    if wide_enough
        && defs::unchanged_since(cx, a, at)
        && defs::operand_unchanged_since(cx, rhs, at)
    {
        return addend_of(s, op, a, rhs);
    }
    Addend::Plain
}

fn addend_of(s: Size, op: BinOp, a: Reg, rhs: Operand) -> Addend
    ensures { TermIs s op a rhs result }
{
    match op {
        BinOp::Shl => match scale_of(rhs) {
            Some(scale) => Addend::Scaled { index: a, scale },
            None => Addend::Plain,
        },
        BinOp::Add => match rhs {
            Operand::Reg { reg } => Addend::Pair {
                base: a,
                index: reg,
            },
            Operand::Imm { bits } => {
                if cx::fits_imm32(s, bits) {
                    Addend::Offset {
                        base: a,
                        disp: word::low_i32(bits),
                    }
                } else {
                    Addend::Plain
                }
            }
        },
        _ => Addend::Plain,
    }
}

fn emit(cx: &mut Cx, s: Size, to: Reg, src: Mem)
    requires { Ready_ cx.old × RegOk cx.old to }
    ensures {
        Did cx.old cx.new (LowInst.Op (Op.Lea s (vreg to) src) ∷ [])
        × (Fine cx.new → (frame_of cx.old).class to.id ≡ Class.Int)
    }
{
    let dst = cx.def_gpr(to);
    cx.op(Op::Lea { s, dst, src });
}

fn indexed(cx: &mut Cx, base: Reg, index: Reg, scale: Scale, disp: i32) -> Mem
    requires { Ready_ cx.old × ReadOk cx.old base × ReadOk cx.old index }
    ensures {
        Did cx.old cx.new []
        × (Fine cx.new
            → (result ≡ Mem.Indexed (vreg base) (vreg index) scale disp)
              × T (has_key (noted_of cx.new) base.id)
              × T (has_key (noted_of cx.new) index.id)
              × ((frame_of cx.old).class base.id ≡ Class.Int)
              × ((frame_of cx.old).class index.id ≡ Class.Int))
    }
{
    let b = cx.use_gpr(base);
    Mem::Indexed {
        base: b,
        index: cx.use_gpr(index),
        scale,
        disp,
    }
}

pub fn add(cx: &mut Cx, s: Size, to: Reg, lhs: Operand, rhs: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → ForLines cx.old cx.new to (bin_of BinOp.Add s lhs rhs))
    }
{
    match lhs {
        Operand::Imm { .. } => false,
        Operand::Reg { reg: a } => match rhs {
            Operand::Reg { reg: b } => add_regs(cx, s, to, a, b),
            Operand::Imm { bits } => {
                cx::fits_imm32(s, bits) && add_disp(cx, s, to, a, word::low_i32(bits))
            }
        },
    }
}

fn add_disp(cx: &mut Cx, s: Size, to: Reg, a: Reg, disp: i32) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old a × SFits w32 disp }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result
            → ForLines cx.old cx.new to
                (bin_of BinOp.Add s (Operand.Reg a) (Operand.Imm (of_z w64 disp))))
    }
{
    let src = match made_of(cx, s, a) {
        Addend::Scaled { index, scale } => scaled(cx.use_gpr(index), scale, disp),
        Addend::Pair { base, index } => indexed(cx, base, index, Scale::X1, disp),
        Addend::Plain | Addend::Offset { .. } => {
            if cx.s.dies(cx.block, a) {
                return false;
            }
            scaled(cx.use_gpr(a), Scale::X1, disp)
        }
    };
    emit(cx, s, to, src);
    true
}

fn add_addend(cx: &mut Cx, s: Size, to: Reg, other: Reg, r: Reg) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old other × ReadOk cx.old r }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result
            → ForLines cx.old cx.new to (bin_of BinOp.Add s (Operand.Reg other) (Operand.Reg r)))
    }
{
    let src = match made_of(cx, s, r) {
        Addend::Scaled { index, scale } => indexed(cx, other, index, scale, 0),
        Addend::Offset { base, disp } => indexed(cx, base, other, Scale::X1, disp),
        Addend::Plain | Addend::Pair { .. } => return false,
    };
    emit(cx, s, to, src);
    true
}

/// Whether the block ends by testing the sum for a carry, which `add` leaves in the flags.
fn is_tested_for_carry(cx: &Cx, to: Reg, a: Reg, b: Reg) -> bool {
    let block = cx.f.blocks[cx.block.id as usize % BLOCKS];
    let Term::Branch {
        test: Test::Int { cond, lhs, rhs, .. },
        ..
    } = block.term
    else {
        return false;
    };
    let (sum, part) = match cond {
        Cond::Ult | Cond::Uge => (lhs, rhs),
        Cond::Ugt | Cond::Ule => (rhs, lhs),
        _ => return false,
    };
    let is_last = block.insts.first.wrapping_add(block.insts.len) == cx.at.wrapping_add(1);
    is_last && cx::is_reg(sum, to) && (cx::is_reg(part, a) || cx::is_reg(part, b))
}

fn add_regs(cx: &mut Cx, s: Size, to: Reg, a: Reg, b: Reg) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × ReadOk cx.old a × ReadOk cx.old b }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result
            → ForLines cx.old cx.new to (bin_of BinOp.Add s (Operand.Reg a) (Operand.Reg b)))
    }
{
    if add_addend(cx, s, to, a, b) || add_addend(cx, s, to, b, a) {
        return true;
    }
    if cx.s.dies(cx.block, a) || cx.s.dies(cx.block, b) {
        return false;
    }
    if is_tested_for_carry(cx, to, a, b) {
        return false;
    }
    let src = indexed(cx, a, b, Scale::X1, 0);
    emit(cx, s, to, src);
    true
}

pub fn shl(cx: &mut Cx, s: Size, to: Reg, lhs: Operand, rhs: Operand) -> bool
    requires { Ready_ cx.old × RegOk cx.old to × OperandOk cx.old lhs × OperandOk cx.old rhs }
    ensures {
        (T (not result) → Did cx.old cx.new [])
        × (T result → LineSelected cx.old cx.new (MidInst.Bin BinOp.Shl s to lhs rhs))
    }
{
    let Operand::Reg { reg } = lhs else {
        return false;
    };
    match scale_of(rhs) {
        Some(scale) if !cx.s.dies(cx.block, reg) => {
            let src = scaled(cx.use_gpr(reg), scale, 0);
            emit(cx, s, to, src);
            true
        }
        _ => false,
    }
}
