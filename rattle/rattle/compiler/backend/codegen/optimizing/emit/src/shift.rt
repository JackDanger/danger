// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations as they are written while the frame lies below the stack pointer.

ghost { from Rattle.low_func.specs.Named use locs_of };
ghost { from Rattle.o3_emission.specs.Stances use IsShifted, Spares };
ghost {
  from Rattle.o3_emit.specs.Shifted use
    IsOffFrame, IsOther, MayLower, is_lea, lowered as spec_lowered, operand_of, rm_address,
    shift_of, with_operand as spec_with_operand, xm_address
};
ghost { from Rattle.x64_layout_theory.specs.Laid use Each };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };

use low_func::regs::Locs;
use low_func::target::Machine;
use wide_low::Loc;
use x64::{Long, Mem, Op, RAX, RSP, Rm, Xm};
use x64_machine::X64;

/// A signal's handler leaves this many bytes below the stack pointer alone.
pub const RED_ZONE: u32 = 128;

fn has_rsp(named: &Locs) -> bool
    requires { named.now.len ≤ 272 }
    ensures { IsFalse result → Each IsOther (locs_of named.now) }
{
    for index in 0..named.len {
        if let Loc::Gpr { reg } = named.locs[index] {
            if reg.n == RSP.n {
                return true;
            }
        }
    }
    false
}

pub fn names_rsp(op: Op, named: &mut Locs) -> bool
    ensures { IsFalse result → Spares op }
{
    named.len = 0;
    X64::reads(op, named);
    X64::writes(op, named);
    has_rsp(named)
}

fn in_rm(rm: Rm) -> Option<Mem>
    ensures { result ≡ rm_address rm }
{
    match rm {
        Rm::Mem { mem } => Some(mem),
        Rm::Reg { .. } => None,
    }
}

fn in_xm(xm: Xm) -> Option<Mem>
    ensures { result ≡ xm_address xm }
{
    match xm {
        Xm::Mem { mem } => Some(mem),
        Xm::Xmm { .. } => None,
    }
}

/// The operand in memory, for the operations that are worth moving.
pub fn operand(op: Op) -> Option<Mem>
    ensures { result ≡ operand_of op }
{
    match op {
        Op::Mov { src, .. }
        | Op::Movzx { src, .. }
        | Op::Movsx { src, .. }
        | Op::Movsxd { src, .. }
        | Op::Alu { src, .. }
        | Op::Imul { src, .. }
        | Op::Cmov { src, .. } => in_rm(src),
        Op::AluTo { dst, .. } | Op::AluImm { dst, .. } | Op::Unary { dst, .. } => in_rm(dst),
        Op::Test { a, .. } | Op::TestImm { a, .. } => in_rm(a),
        Op::Store { dst, .. }
        | Op::StoreImm { dst, .. }
        | Op::FloatStore { dst, .. }
        | Op::VecStore { dst, .. }
        | Op::Long {
            op: Long::Store { dst, .. },
        } => Some(dst),
        Op::Lea { src, .. }
        | Op::FloatLoad { src, .. }
        | Op::VecLoad { src, .. }
        | Op::Long {
            op: Long::Load { src, .. },
        } => Some(src),
        Op::FloatArith { src, .. } => in_xm(src),
        _ => None,
    }
}

pub fn with_operand(op: Op, mem: Mem) -> Op
    ensures { result ≡ spec_with_operand op mem }
{
    let rm = Rm::Mem { mem };
    match op {
        Op::Mov { s, dst, .. } => Op::Mov { s, dst, src: rm },
        Op::Movzx { from, dst, .. } => Op::Movzx { from, dst, src: rm },
        Op::Movsx { from, to, dst, .. } => Op::Movsx {
            from,
            to,
            dst,
            src: rm,
        },
        Op::Movsxd { dst, .. } => Op::Movsxd { dst, src: rm },
        Op::Alu { op, w, dst, .. } => Op::Alu {
            op,
            w,
            dst,
            src: rm,
        },
        Op::Imul { s, dst, .. } => Op::Imul { s, dst, src: rm },
        Op::Cmov { cond, s, dst, .. } => Op::Cmov {
            cond,
            s,
            dst,
            src: rm,
        },
        Op::AluTo { op, w, src, .. } => Op::AluTo {
            op,
            w,
            dst: rm,
            src,
        },
        Op::AluImm { op, imm, .. } => Op::AluImm { op, dst: rm, imm },
        Op::Unary { op, w, .. } => Op::Unary { op, w, dst: rm },
        Op::Test { w, b, .. } => Op::Test { w, a: rm, b },
        Op::TestImm { imm, .. } => Op::TestImm { a: rm, imm },
        Op::Store { w, src, .. } => Op::Store { w, dst: mem, src },
        Op::StoreImm { imm, .. } => Op::StoreImm { dst: mem, imm },
        Op::FloatStore { f, src, .. } => Op::FloatStore { f, dst: mem, src },
        Op::VecStore { src, .. } => Op::VecStore { dst: mem, src },
        Op::Long {
            op: Long::Store { src, .. },
        } => Op::Long {
            op: Long::Store { dst: mem, src },
        },
        Op::Lea { s, dst, .. } => Op::Lea { s, dst, src: mem },
        Op::FloatLoad { f, dst, .. } => Op::FloatLoad { f, dst, src: mem },
        Op::VecLoad { dst, .. } => Op::VecLoad { dst, src: mem },
        Op::Long {
            op: Long::Load { dst, .. },
        } => Op::Long {
            op: Long::Load { dst, src: mem },
        },
        Op::FloatArith {
            op,
            f,
            dst,
            first,
            ..
        } => Op::FloatArith {
            op,
            f,
            dst,
            first,
            src: Xm::Mem { mem },
        },
        _ => op,
    }
}

/// The same address, from a stack pointer that is `top` higher.
fn lowered(mem: Mem, top: u32) -> Mem
    requires { top < 2 ^ 31 }
    ensures { result ≡ spec_lowered top mem }
{
    match mem {
        Mem::Base { base, disp } if base.n == RSP.n && disp >= 0 => Mem::Base {
            base,
            disp: disp - top as i32,
        },
        Mem::Indexed {
            base,
            index,
            scale,
            disp,
        } if base.n == RSP.n && disp >= 0 => Mem::Indexed {
            base,
            index,
            scale,
            disp: disp - top as i32,
        },
        _ => mem,
    }
}

fn is_on_frame(mem: Mem) -> bool
    ensures { IsFalse result → IsOffFrame mem }
{
    match mem {
        Mem::Base { base, .. } | Mem::Indexed { base, .. } => base.n == RSP.n,
        Mem::Scaled { .. } => false,
    }
}

/// An index or a pointer may reach all of the frame.
fn may_lower(mem: Mem, top: u32, is_taken: bool) -> bool
    requires { top < 2 ^ 31 }
    ensures { IsTrue result → MayLower top is_taken mem }
{
    let is_small = top <= RED_ZONE;
    match mem {
        Mem::Base { base, disp } => {
            base.n == RSP.n
                && disp >= 0
                && (is_small || (!is_taken && top <= disp as u32 + RED_ZONE))
        }
        Mem::Indexed {
            base,
            index,
            disp,
            ..
        } => base.n == RSP.n && index.n != RSP.n && disp >= 0 && is_small,
        Mem::Scaled { .. } => false,
    }
}

pub fn shifted(op: Op, top: u32) -> Op
    requires { top < 2 ^ 31 }
    ensures { result ≡ shift_of top op }
{
    match operand(op) {
        Some(mem) => with_operand(op, lowered(mem, top)),
        None => op,
    }
}

const ELSEWHERE: Mem = Mem::Base { base: RAX, disp: 0 };

fn takes_address(op: Op) -> bool
    ensures { result ≡ is_lea op }
{
    matches!(op, Op::Lea { .. })
}

pub fn can_shift(op: Op, top: u32, named: &mut Locs) -> bool
    requires { top < 2 ^ 31 }
    ensures { IsTrue result → IsShifted top op (shift_of top op) }
{
    if let Some(mem) = operand(op) {
        if is_on_frame(mem) {
            return may_lower(mem, top, takes_address(op))
                && !names_rsp(with_operand(op, ELSEWHERE), named);
        }
    }
    !names_rsp(op, named)
}
