// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms that an instruction's operand may take besides a register: memory, where a load folds
//! into its only reader, and an immediate.

ghost {
  from Rattle.select_base.specs.Views use Emitted, Fine, OperandIn, OperandOk, ReadOk, SameFrame
};
ghost { from Rattle.wide_x64_low.specs.Low use LowInst as X64Inst };
ghost { from Rattle.x64_select.specs.At use Did, Ready as Ready_ };
ghost { from Rattle.x64_select.specs.Narrowing use LoadedBy };
ghost { from Rattle.x64_select.specs.Steps use Applied };
ghost { from Rattle.x64_select.specs.Views use InMemory, Placed, PlacedX };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Rules.Floats use float_at };

use crate::cx;
use crate::cx::Cx;
use machine::{Float, Width};
use mid::{Addr, INSTS, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::operand::same;
use select_base::defs;
use select_base::defs::Found;
use support::word;
use x64::{AluOp, Op, Rm, Xm};

/// Where in memory the low `w` bits are now that the operand held at `point`. The instruction at
/// `reader` is the one that reads it.
pub fn from_memory(cx: &mut Cx, w: Width, operand: Operand, point: u32, reader: u32) -> Option<Addr>
    requires { Ready_ cx.old × OperandIn cx.old operand × (point ≤ cx.old.at) }
    ensures { Did cx.old cx.new [] × InMemory cx.old w operand point result }
{
    from_memory_among(cx, w, operand, point, reader, reader)
}

/// Whether the current instruction chooses the operand, or reads it twice. It then needs it in a
/// register. A spread reads one side only.
fn is_chosen(cx: &Cx, operand: Operand) -> bool {
    match cx.f.insts[cx.at as usize % INSTS] {
        Inst::Select { yes, no, .. } => same(yes, operand) || same(no, operand),
        Inst::FloatBin { lhs, rhs, .. } => lhs.id == rhs.id,
        Inst::Bin { lhs, rhs, .. } => same(lhs, rhs),
        Inst::Lanes {
            op: LaneOp::Vector {
                op: VectorOp::SpreadLow | VectorOp::SpreadHigh,
            },
            ..
        } => false,
        Inst::Lanes { lhs, rhs, .. } => same(lhs, rhs),
        _ => false,
    }
}

/// The same, where the rows from `first` to `last` read it.
fn from_memory_among(
    cx: &mut Cx,
    w: Width,
    operand: Operand,
    point: u32,
    first: u32,
    last: u32,
) -> Option<Addr>
    requires { Ready_ cx.old × OperandIn cx.old operand × (point ≤ cx.old.at) }
    ensures { Did cx.old cx.new [] × InMemory cx.old w operand point result }
{
    let found = load_among(cx, operand, point, first, last)?;
    if word::bytes(found.w) >= word::bytes(w) && !is_chosen(cx, operand) {
        Some(found.addr)
    } else {
        None
    }
}

/// A load whose bytes are still in memory.
#[derive(Clone, Copy)]
pub struct Loaded {
    pub w: Width,
    pub addr: Addr,
}

/// The load that wrote what the operand held at `point`, if only these rows read it.
fn load_among(cx: &mut Cx, operand: Operand, point: u32, first: u32, last: u32) -> Option<Loaded>
    requires { Ready_ cx.old × OperandIn cx.old operand × (point ≤ cx.old.at) }
    ensures { Did cx.old cx.new [] × LoadedBy cx.old operand point result }
{
    let Operand::Reg { reg } = operand else {
        return None;
    };
    let Found::Def {
        inst: Inst::Load { w: got, addr, .. },
        at,
    } = defs::sole_def_among(cx, reg, point, first, last)
    else {
        return None;
    };
    if defs::addr_unchanged_since(cx, addr, at) && defs::memory_unchanged_since(cx.f, at, cx.at) {
        return Some(Loaded { w: got, addr });
    }
    None
}

/// The load that may fold into the current instruction.
pub fn load_of(cx: &mut Cx, operand: Operand) -> Option<Loaded>
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] × LoadedBy cx.old operand cx.old.at result }
{
    let at = cx.at;
    load_among(cx, operand, at, at, at)
}

pub fn folds(cx: &mut Cx, w: Width, operand: Operand, reader: u32) -> bool
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] }
{
    folds_among(cx, w, operand, reader, reader)
}

pub fn folds_among(cx: &mut Cx, w: Width, operand: Operand, first: u32, last: u32) -> bool
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures { Did cx.old cx.new [] }
{
    let at = cx.at;
    match from_memory_among(cx, w, operand, at, first, last) {
        Some(_) => true,
        None => false,
    }
}

/// Where the current instruction reads the low `w` bits of the operand.
pub fn rm_operand(cx: &mut Cx, w: Width, operand: Operand) -> Rm
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Placed cx.old cx.new code w result operand)
    }
{
    let at = cx.at;
    rm_for(cx, w, operand, at)
}

/// The same, where the current instruction absorbs the one at `reader`, which reads the operand.
pub fn rm_for(cx: &mut Cx, w: Width, operand: Operand, reader: u32) -> Rm
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Placed cx.old cx.new code w result operand)
    }
{
    rm_among(cx, w, operand, reader, reader)
}

/// The same, where it absorbs the rows from `first` to `last`.
pub fn rm_among(cx: &mut Cx, w: Width, operand: Operand, first: u32, last: u32) -> Rm
    requires { Ready_ cx.old × OperandOk cx.old operand }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Placed cx.old cx.new code w result operand)
    }
{
    let at = cx.at;
    match from_memory_among(cx, w, operand, at, first, last) {
        Some(addr) => cx::mem_operand(cx, addr),
        None => cx::rm(cx::in_gpr(cx, operand)),
    }
}

fn width_of(f: Float) -> Width
    ensures { result ≡ float_at f }
{
    match f {
        Float::F32 => Width::W32,
        Float::F64 => Width::W64,
    }
}

/// Where the current instruction reads a float.
pub fn xm_operand(cx: &mut Cx, f: Float, reg: Reg) -> Xm
    requires { Ready_ cx.old × ReadOk cx.old reg }
    ensures { Did cx.old cx.new [] × (Fine cx.new → PlacedX cx.old cx.new f result reg) }
{
    let at = cx.at;
    match from_memory(cx, width_of(f), Operand::Reg { reg }, at, at) {
        Some(addr) => Xm::Mem {
            mem: cx::mem(cx, addr),
        },
        None => Xm::Xmm {
            xmm: cx.use_xmm(reg),
        },
    }
}

/// `dst op= by`, with `by` as an immediate if it fits.
pub fn apply(cx: &mut Cx, op: AluOp, w: Width, dst: Rm, by: Operand)
    requires { Ready_ cx.old × OperandOk cx.old by }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (code : List X64Inst) × Emitted cx.old cx.new code
              × Applied cx.old cx.new code op w dst by)
    }
{
    match cx::immediate(w, by) {
        Some(imm) => cx.op(Op::AluImm { op, dst, imm }),
        None => {
            let src = cx::in_gpr(cx, by);
            cx.op(Op::AluTo { op, w, dst, src });
        }
    }
}
