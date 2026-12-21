// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How Mid's registers, constants and addresses are written in Low. A register named `to` is the
//! Mid register that an instruction writes, and `dst` is a Low one.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Shape use operand_regs };
ghost {
  from Rattle.select_base.specs.Views use AddrOk, Emitted, Fine, OperandOk, RegOk, SameFrame
};
ghost { from Rattle.selected.specs.Lemmas.Registers use Lone };
ghost { from Rattle.wide_low.types use Inst as LowInst };
ghost { from Rattle.wide_x64_low.specs.Low use LowInst as X64Inst };
ghost { from Rattle.x64.types use Mem-Type as Mem, Op-Type as Op, Rm };
ghost { from Rattle.x64_select.specs.At use Did, Ready as Ready_, choice_now, frame_of };
ghost { from Rattle.x64_select.specs.Steps use take_gpr };
ghost {
  from Rattle.x64_select.specs.Views use
    Held, HeldX, ImmediateOf, IsWord, Noted, Short, Spelled, same_reg
};
ghost { from Rattle.x64_select_theory.specs.Lemmas.Operands use set_code };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.FloatKit use take_of, xorps };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Sources use mem_names, rm_names };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::rules::Rules;
use ids::Class;
use machine::{Reg, Size, Vreg, Width};
use mid::{Addr, Base, Index, Operand};
use refusal::Refusal;
use select_base::cx::{class, vreg_number};
use support::word;
use wide_low::Loc;
use x64::{Imm, Mem, Op, PackedOp, RSP, Rm, Whole, Xm};

pub type Cx<'a> = select_base::cx::CxOf<'a, Rules>;

fn xmm_to_gpr(cx: &mut Cx, dst: Reg, src: Vreg)
    requires { Ready_ cx.old }
    ensures { Did cx.old cx.new (LowInst.Op (Op.FromXmm Size.S64 dst src) ∷ []) }
{
    let s = Size::S64;
    cx.op(Op::FromXmm { s, dst, src });
}

fn gpr_to_xmm(cx: &mut Cx, dst: Vreg, src: Reg)
    requires { Ready_ cx.old }
    ensures { Did cx.old cx.new (LowInst.Op (Op.ToXmm Size.S64 dst src) ∷ []) }
{
    let s = Size::S64;
    cx.op(Op::ToXmm { s, dst, src });
}

/// Puts the operand's value in `dst` without changing the flags.
pub fn materialize(cx: &mut Cx, dst: Reg, src: Operand)
    requires { Ready_ cx.old × OperandOk cx.old src }
    ensures {
        Did cx.old cx.new (set_code (choice_now cx.old) dst src)
        × (Fine cx.new → Noted cx.new (operand_regs src) × IsWord cx.old src)
    }
{
    match src {
        Operand::Imm { bits } => cx.op(Op::Const { dst, value: bits }),
        Operand::Reg { reg } => match class(cx.f, reg) {
            Class::Int => {
                let from = cx.use_gpr(reg);
                cx.move_gpr(dst, from);
            }
            Class::Float => {
                let from = cx.use_xmm(reg);
                xmm_to_gpr(cx, dst, from);
            }
            Class::Low | Class::High => cx.refuse(Refusal::Internal),
        },
    }
}

/// Whether the operand is a register that is still read after the line that writes `to`.
pub fn outlives(cx: &Cx, to: mid::Reg, operand: Operand) -> bool
    requires { Ready_ cx.now × OperandOk cx.now operand }
{
    match operand {
        Operand::Imm { .. } => false,
        Operand::Reg { reg } => reg.id != to.id && !cx.s.dies(cx.block, reg),
    }
}

/// `dst ^= other`
pub fn xor(cx: &mut Cx, dst: Vreg, other: Vreg)
    requires { Ready_ cx.old }
    ensures { Did cx.old cx.new (LowInst.Op (xorps dst other) ∷ []) }
{
    let op = PackedOp::Xorps;
    cx.op(Op::Vector {
        by: Whole::Packed { op },
        dst,
        first: dst,
        src: Xm::Xmm { xmm: other },
    });
}

/// Puts the operand's value in the low half of `dst` without changing the flags.
pub fn materialize_xmm(cx: &mut Cx, dst: Vreg, src: Operand)
    requires { Ready_ cx.old × OperandOk cx.old src }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × HeldX cx.old cx.new code dst src)
    }
{
    if let Operand::Imm { bits: 0 } = src {
        // `xorps` reads its destination, which holds nothing yet.
        cx.havoc(Loc::Xmm { xmm: dst });
        return xor(cx, dst, dst);
    }
    if let Operand::Reg { reg } = src {
        if class(cx.f, reg) == Class::Float {
            let from = cx.use_xmm(reg);
            return cx.move_xmm(dst, from);
        }
    }
    let from = in_gpr(cx, src);
    gpr_to_xmm(cx, dst, from);
}

/// Moves `src` to the virtual register for `to`, whichever its class.
pub fn move_result(cx: &mut Cx, to: mid::Reg, src: Reg)
    requires { Ready_ cx.old × RegOk cx.old to }
    ensures {
        Did cx.old cx.new (take_gpr ((frame_of cx.old).class to.id) to src)
        × (Fine cx.new → Lone ((frame_of cx.old).class to.id))
    }
{
    let n = vreg_number::<Rules>(to);
    match class(cx.f, to) {
        Class::Int => cx.move_gpr(Reg { n }, src),
        Class::Float => gpr_to_xmm(cx, Vreg { n }, src),
        Class::Low | Class::High => cx.refuse(Refusal::Internal),
    }
}

pub fn move_result_xmm(cx: &mut Cx, to: mid::Reg, src: Vreg)
    requires { Ready_ cx.old × RegOk cx.old to }
    ensures {
        Did cx.old cx.new (take_of ((frame_of cx.old).class to.id) to src)
        × (Fine cx.new → Lone ((frame_of cx.old).class to.id))
    }
{
    let n = vreg_number::<Rules>(to);
    match class(cx.f, to) {
        Class::Int => xmm_to_gpr(cx, Reg { n }, src),
        Class::Float => cx.move_xmm(Vreg { n }, src),
        Class::Low | Class::High => cx.refuse(Refusal::Internal),
    }
}

/// A general register that holds the operand's value, as a source.
pub fn in_gpr(cx: &mut Cx, src: Operand) -> Reg
    requires { Ready_ cx.old × OperandOk cx.old src }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Held cx.old cx.new code result src)
    }
{
    if let Operand::Reg { reg } = src {
        if class(cx.f, reg) == Class::Int {
            return cx.use_gpr(reg);
        }
    }
    let t = cx.fresh();
    materialize(cx, t, src);
    t
}

/// The address `by` bytes after `addr`.
pub fn mem_at_offset(cx: &mut Cx, addr: Addr, by: u32) -> Mem
    requires { Ready_ cx.old × AddrOk cx.old addr }
    ensures { Did cx.old cx.new [] × (Fine cx.new → Spelled cx.old cx.new addr by result) }
{
    let mut sum = addr.disp as i64 + by as i64;
    let mut base = RSP;
    match addr.base {
        Base::Reg { reg } => base = cx.use_gpr(reg),
        Base::Area => sum += 8 * cx.out.outgoing as i64,
    }
    if sum > i32::MAX as i64 {
        cx.refuse(Refusal::FrameTooLarge);
        sum = 0;
    }
    let disp = sum as i32;
    match addr.index {
        Index::None => Mem::Base { base, disp },
        Index::Scaled { reg, scale } => Mem::Indexed {
            base,
            index: cx.use_gpr(reg),
            scale,
            disp,
        },
    }
}

pub fn mem(cx: &mut Cx, addr: Addr) -> Mem
    requires { Ready_ cx.old × AddrOk cx.old addr }
    ensures { Did cx.old cx.new [] × (Fine cx.new → Spelled cx.old cx.new addr 0 result) }
{
    mem_at_offset(cx, addr, 0)
}

pub fn mem_operand(cx: &mut Cx, addr: Addr) -> Rm
    requires { Ready_ cx.old × AddrOk cx.old addr }
    ensures {
        Did cx.old cx.new []
        × (Fine cx.new → (m : Mem) × (result ≡ Rm.Mem m) × Spelled cx.old cx.new addr 0 m)
    }
{
    let mem = mem(cx, addr);
    Rm::Mem { mem }
}

pub fn rm(reg: Reg) -> Rm
    ensures { result ≡ Rm.Reg reg }
{
    Rm::Reg { reg }
}

pub fn is_reg(operand: Operand, r: mid::Reg) -> bool
    ensures { result ≡ same_reg operand r }
{
    match operand {
        Operand::Reg { reg } => reg.id == r.id,
        Operand::Imm { .. } => false,
    }
}

/// Whether a sign-extended 32-bit immediate gives the value at this size.
pub fn fits_imm32(s: Size, bits: u64) -> bool
    ensures { T result → Short s bits }
{
    s == Size::S32 || word::fits_i32(bits)
}

/// The operand's low `w` bits as an immediate of that width.
pub fn immediate(w: Width, operand: Operand) -> Option<Imm>
    ensures { ImmediateOf w operand result }
{
    let Operand::Imm { bits } = operand else {
        return None;
    };
    let low = word::low(w, bits);
    let value = word::low_i32(bits);
    let imm = match w {
        Width::W8 => Imm::I8 { bits: low as u8 },
        Width::W16 => Imm::I16 { bits: low as u16 },
        Width::W32 => Imm::I32 { bits: low as u32 },
        Width::W64 => Imm::I64 { value },
    };
    if w != Width::W64 || word::fits_i32(bits) {
        return Some(imm);
    }
    None
}

fn mem_names(m: Mem, r: Reg) -> bool
    ensures { result ≡ mem_names m r.n }
{
    match m {
        Mem::Base { base, .. } => base.n == r.n,
        Mem::Indexed { base, index, .. } => base.n == r.n || index.n == r.n,
        Mem::Scaled { index, .. } => index.n == r.n,
    }
}

pub fn rm_names(p: Rm, r: Reg) -> bool
    ensures { result ≡ rm_names p r.n }
{
    match p {
        Rm::Reg { reg } => reg.n == r.n,
        Rm::Mem { mem } => mem_names(mem, r),
    }
}
