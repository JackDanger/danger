// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A step on a shared word, in line.

ghost { from Rattle.abi_theory.specs.Signed use places_at, where_of };
ghost { from Rattle.low_func.specs.Named use CallFits, SignatureFits, WordsFit };
ghost { from Rattle.wide_run.specs.Places use gpr };
ghost { from Rattle.x64.types use Coding, Inst, Mem-Type as Mem };
ghost { from Rattle.x64_asm.specs.Steps use load_from, operand };
ghost { from Rattle.x64_layout.specs.Steps use Aimed, Are, InLine, Stepping };
ghost { from Rattle.x64_layout_theory.specs.Laid use Aims, InRegister, IsAfar, Loads };
ghost { from Rattle.x64_layout_theory.specs.Running use PushesAll, Room };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::emit::push_inst;
use ids::{At, Atomic, FnId, Run, Signature, Signatures};
use machine::{Reg, Size, Width};
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Inst as Line};
use x64::{Coding, Inst, Mem, Narrow, Op, RAX, RDI, RDX, RSI, RSP, Rm, SyncOp};
use x64_asm::Code;

const WORD: Mem = Mem::Base { base: RDI, disp: 0 };

fn plain(op: Op) -> Inst
    ensures { result ≡ Inst.Op Coding.Plain op }
{
    Inst::Op {
        coding: Coding::Plain,
        op,
    }
}

/// The low `w` bits of `rsi` go to `rax`, with zeros above them.
fn operand(w: Width) -> Inst
    ensures { result ≡ operand w }
{
    let (dst, src) = (RAX, Rm::Reg { reg: RSI });
    match w {
        Width::W8 => plain(Op::Movzx {
            from: Narrow::N8,
            dst,
            src,
        }),
        Width::W16 => plain(Op::Movzx {
            from: Narrow::N16,
            dst,
            src,
        }),
        Width::W32 => plain(Op::Mov {
            s: Size::S32,
            dst,
            src,
        }),
        Width::W64 => plain(Op::Mov {
            s: Size::S64,
            dst,
            src,
        }),
    }
}

fn synced(op: SyncOp, w: Width, reg: Reg) -> Inst
    ensures { result ≡ Inst.Sync op w (Mem.Base (record { n = 7 }) (pos 0)) reg }
{
    Inst::Sync {
        op,
        w,
        mem: WORD,
        reg,
    }
}

fn load(w: Width, mem: Mem) -> Inst
    ensures { result ≡ load_from w mem }
{
    Inst::Sync {
        op: SyncOp::Load,
        w,
        mem,
        reg: RAX,
    }
}

fn at(base: Reg) -> Mem
    ensures { result ≡ Mem.Base base (pos 0) }
{
    Mem::Base { base, disp: 0 }
}

fn is_base(reg: Reg) -> bool
    ensures { T result → InRegister (gpr reg.n) }
{
    reg.n < FIRST_VIRTUAL && reg.n != RSP.n
}

fn is_afar(mem: Mem) -> bool
    ensures { T result → IsAfar mem }
{
    match mem {
        Mem::Base { base, .. } => is_base(base),
        Mem::Indexed { base, index, .. } => is_base(base) && is_base(index),
        Mem::Scaled { index, .. } => is_base(index),
    }
}

/// The place whose address the line puts in `rax`.
fn aim_of(line: &Line) -> Option<Mem>
    ensures { IfSome result (Aims line.now) }
{
    match *line {
        Line::Op {
            op: Op::Lea {
                s: Size::S64,
                dst: Reg { n: 0 },
                src,
            },
        } if is_afar(src) => Some(src),
        Line::Move {
            dst: Loc::Gpr { reg: Reg { n: 0 } },
            src: Loc::Gpr { reg: base },
        } if is_base(base) => Some(at(base)),
        _ => None,
    }
}

/// How much the callee loads, if it is a load in line.
fn load_width(sigs: &Signatures, callee: FnId) -> Option<Width>
    requires { SignatureFits sigs.now callee }
    ensures { IfSome result λ w. Loads w (places_at sigs.now callee.id) }
{
    let sig = sigs.of[callee.id as usize];
    if !suits(sigs, sig) {
        return None;
    }
    match sig.step {
        Atomic::Load => Some(Width::W64),
        Atomic::LoadAt { w } => Some(w),
        _ => None,
    }
}

/// Writes one instruction for a load and the line before it, if that only makes its address.
pub fn aimed(sigs: &Signatures, first: &Line, second: &Line, out: &mut Code) -> bool
    requires { CallFits sigs.now second.now × Room out.old }
    ensures {
        (T result → Aimed sigs.now out.old out.new first.now second.now)
        × (result ≡ false → out.new ≡ out.old)
        × Room out.new
    }
{
    let Line::Call { callee } = *second else {
        return false;
    };
    let Some(mem) = aim_of(first) else {
        return false;
    };
    let Some(w) = load_width(sigs, callee) else {
        return false;
    };
    push_inst(out, load(w, mem));
    true
}

/// The operand goes to `rax`, where the instruction that syncs leaves the result.
fn through_rax(out: &mut Code, op: SyncOp, w: Width, reg: Reg)
    requires { Room out.old }
    ensures {
        PushesAll
          (operand w ∷ Inst.Sync op w (Mem.Base (record { n = 7 }) (pos 0)) reg ∷ [])
          out.old out.new
        × Room out.new
    }
{
    push_inst(out, operand(w));
    push_inst(out, synced(op, w, reg));
}

fn is_gpr(at: At, reg: Reg) -> bool
    ensures { T result → where_of at ≡ gpr reg.n }
{
    match at {
        At::Gpr { n } => n as u32 == reg.n,
        At::Xmm { .. } | At::Stack { .. } => false,
    }
}

/// Whether the run of places is these registers.
fn are(sigs: &Signatures, ats: Run, regs: &[Reg]) -> bool
    requires { WordsFit ats }
    ensures { T result → Are sigs.now ats regs.now }
{
    if ats.len as usize != regs.len() {
        return false;
    }
    for k in 0..regs.len() {
        if !is_gpr(sigs.ats[ats.first as usize + k], regs[k]) {
            return false;
        }
    }
    true
}

/// Whether the words travel where the step's instructions have them.
pub fn suits(sigs: &Signatures, sig: Signature) -> bool
    requires { WordsFit sig.params × WordsFit sig.results }
    ensures { T result → Stepping sigs.now sig }
{
    match sig.step {
        Atomic::None => false,
        Atomic::Load | Atomic::LoadAt { .. } => {
            are(sigs, sig.params, &[RAX]) && are(sigs, sig.results, &[RAX])
        }
        Atomic::CompareSwapAt { .. } => {
            are(sigs, sig.params, &[RDI, RSI, RDX]) && are(sigs, sig.results, &[RAX])
        }
        Atomic::AddAt { .. } | Atomic::SwapAt { .. } => {
            are(sigs, sig.params, &[RDI, RSI]) && are(sigs, sig.results, &[RAX])
        }
    }
}

/// Writes the instructions of the callee's step, and returns false where the callee is to be called.
pub fn in_line(sigs: &Signatures, callee: FnId, out: &mut Code) -> bool
    requires { SignatureFits sigs.now callee × Room out.old }
    ensures { InLine sigs.now out.old out.new callee result × Room out.new }
{
    let sig = sigs.of[callee.id as usize];
    if !suits(sigs, sig) {
        return false;
    }
    match sig.step {
        Atomic::None => return false,
        Atomic::Load => push_inst(out, load(Width::W64, at(RAX))),
        Atomic::LoadAt { w } => push_inst(out, load(w, at(RAX))),
        Atomic::AddAt { w } => through_rax(out, SyncOp::Add, w, RAX),
        Atomic::SwapAt { w } => through_rax(out, SyncOp::Swap, w, RAX),
        Atomic::CompareSwapAt { w } => through_rax(out, SyncOp::CompareSwap, w, RDX),
    }
    true
}
