// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One Low instruction as machine code, with each spill slot as a memory operand. A slot in a
//! position that cannot be memory is left as it is, and `verify` refuses it.

ghost { from Rattle.ids.specs.TheConstants use FNS };
ghost { from Rattle.low_func.specs.Named use CallFits };
ghost { from Rattle.x64.types use Rm };
ghost {
  from Rattle.x64_layout.specs.View use
    CallItems, Called, Emitted, InstFits, LocFits, at_span, move_of, place_of
};
ghost {
  from Rattle.x64_layout_theory.specs.Frames use
    OpFits, RmFits, XmFits, alu_dst_of, constant_of, placed_of, read_of, read_xm_of, written_of
};
ghost { from Rattle.x64_layout_theory.specs.Running use Room };

use crate::emit::{push, push_op};
use crate::frame::Frame;
use crate::{frame, steps};
use block_order::graph::is_self_move;
use ids::{ATS, At, FNS, FnId, Signatures};
use machine::{Reg, Size, Vreg, Width};
use support::word;
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Inst};
use x64::{AluOp, Imm, Long, Mem, Op, R10, Rm, Xm};
use x64_asm::{Code, Item};
use x64_support::imm_width;

/// What a side of a move is to the processor.
#[derive(Drop)]
enum Place {
    Gpr { reg: Reg },
    Xmm { xmm: Vreg },
    Word { mem: Mem },
    Vector { mem: Mem },
}

fn place_of(frame: Frame, loc: Loc) -> Place
    requires { LocFits frame loc }
    ensures { result ≡ place_of frame loc }
{
    match loc {
        Loc::Gpr { reg } => match read(frame, Rm::Reg { reg }) {
            Rm::Reg { reg } => Place::Gpr { reg },
            Rm::Mem { mem } => Place::Word { mem },
        },
        Loc::Xmm { xmm } => match read_xm(frame, Xm::Xmm { xmm }) {
            Xm::Xmm { xmm } => Place::Xmm { xmm },
            Xm::Mem { mem } => Place::Vector { mem },
        },
        Loc::In { nth } => Place::Word {
            mem: frame.incoming(nth),
        },
        Loc::Out { nth } => Place::Word {
            mem: frame::outgoing(nth),
        },
    }
}

/// The move, if the processor has it. `shape::fits` rules the others out.
fn move_op(dst: Place, src: Place) -> Option<Op>
    ensures { result ≡ move_of dst src }
{
    let op = match dst {
        Place::Gpr { reg: dst } => match src {
            Place::Gpr { reg } => Op::Mov {
                s: Size::S64,
                dst,
                src: Rm::Reg { reg },
            },
            Place::Word { mem } => Op::Mov {
                s: Size::S64,
                dst,
                src: Rm::Mem { mem },
            },
            _ => return None,
        },
        Place::Xmm { xmm: dst } => match src {
            Place::Xmm { xmm } => Op::Movaps { dst, src: xmm },
            Place::Vector { mem } => Op::VecLoad { dst, src: mem },
            _ => return None,
        },
        Place::Word { mem: dst } => match src {
            Place::Gpr { reg } => Op::Store {
                w: Width::W64,
                dst,
                src: reg,
            },
            _ => return None,
        },
        Place::Vector { mem: dst } => match src {
            Place::Xmm { xmm } => Op::VecStore { dst, src: xmm },
            _ => return None,
        },
    };
    Some(op)
}

/// A move takes as much of a vector register as the function uses.
fn at_span(frame: Frame, op: Op) -> Op
    ensures { result ≡ at_span frame.span op }
{
    if frame.span == 16 {
        return op;
    }
    let op = match op {
        Op::Movaps { dst, src } => Long::Move { dst, src },
        Op::VecLoad { dst, src } => Long::Load { dst, src },
        Op::VecStore { dst, src } => Long::Store { dst, src },
        _ => return op,
    };
    Op::Long { op }
}

fn read(frame: Frame, rm: Rm) -> Rm
    requires { RmFits frame.cells rm }
    ensures { result ≡ read_of frame.cells rm }
{
    match rm {
        Rm::Reg { reg } if reg.n >= FIRST_VIRTUAL => {
            let mem = frame.cell(reg);
            Rm::Mem { mem }
        }
        _ => rm,
    }
}

fn read_xm(frame: Frame, xm: Xm) -> Xm
    requires { XmFits frame.vectors frame.span xm }
    ensures { result ≡ read_xm_of frame.vectors frame.span xm }
{
    match xm {
        Xm::Xmm { xmm } if xmm.n >= FIRST_VIRTUAL => {
            let mem = frame.xmm_cell(xmm);
            Xm::Mem { mem }
        }
        _ => xm,
    }
}

/// A spill slot is only written at its full width.
fn written(frame: Frame, w: Width, rm: Rm) -> Rm
    requires { RmFits frame.cells rm }
    ensures { result ≡ written_of frame.cells w rm }
{
    if w == Width::W64 { read(frame, rm) } else { rm }
}

fn alu_dst(frame: Frame, op: AluOp, w: Width, rm: Rm) -> Rm
    requires { RmFits frame.cells rm }
    ensures { result ≡ alu_dst_of frame.cells op w rm }
{
    if op == AluOp::Cmp {
        read(frame, rm)
    } else {
        written(frame, w, rm)
    }
}

fn constant(frame: Frame, dst: Reg, value: u64) -> Op
    requires { RmFits frame.cells (Rm.Reg dst) }
    ensures { result ≡ constant_of frame.cells dst value }
{
    if dst.n >= FIRST_VIRTUAL && word::fits_i32(value) {
        Op::StoreImm {
            dst: frame.cell(dst),
            imm: Imm::I64 {
                value: word::low_i32(value),
            },
        }
    } else {
        Op::Const { dst, value }
    }
}

/// Puts memory where a spill slot stands, at the operands that `fold_of` in `x64_machine` allows.
fn placed(frame: Frame, op: Op) -> Op
    requires { OpFits frame.cells frame.vectors frame.span op }
    ensures { result ≡ placed_of frame.cells frame.vectors frame.span op }
{
    match op {
        Op::Const { dst, value } => constant(frame, dst, value),
        Op::Mov { s, dst, src } => Op::Mov {
            s,
            dst,
            src: read(frame, src),
        },
        Op::Movzx { from, dst, src } => Op::Movzx {
            from,
            dst,
            src: read(frame, src),
        },
        Op::Movsx { from, to, dst, src } => Op::Movsx {
            from,
            to,
            dst,
            src: read(frame, src),
        },
        Op::Movsxd { dst, src } => Op::Movsxd {
            dst,
            src: read(frame, src),
        },
        Op::Alu { op, w, dst, src } => Op::Alu {
            op,
            w,
            dst,
            src: read(frame, src),
        },
        Op::AluTo { op, w, dst, src } => Op::AluTo {
            op,
            w,
            dst: alu_dst(frame, op, w, dst),
            src,
        },
        Op::AluImm { op, dst, imm } => Op::AluImm {
            op,
            dst: alu_dst(frame, op, imm_width(imm), dst),
            imm,
        },
        Op::Test { w, a, b } => Op::Test {
            w,
            a: read(frame, a),
            b,
        },
        Op::TestImm { a, imm } => Op::TestImm {
            a: read(frame, a),
            imm,
        },
        Op::Unary { op, w, dst } => Op::Unary {
            op,
            w,
            dst: written(frame, w, dst),
        },
        Op::Shift { op, s, dst, count } => Op::Shift {
            op,
            s,
            dst: written(frame, word::width_of(s), dst),
            count,
        },
        Op::ShiftCl { op, s, dst } => Op::ShiftCl {
            op,
            s,
            dst: written(frame, word::width_of(s), dst),
        },
        Op::Imul { s, dst, src } => Op::Imul {
            s,
            dst,
            src: read(frame, src),
        },
        Op::ImulImm { s, dst, src, imm } => Op::ImulImm {
            s,
            dst,
            src: read(frame, src),
            imm,
        },
        Op::Wide { op, s, src } => Op::Wide {
            op,
            s,
            src: read(frame, src),
        },
        Op::Bits { op, s, dst, src } => Op::Bits {
            op,
            s,
            dst,
            src: read(frame, src),
        },
        Op::Three {
            op,
            s,
            dst,
            src,
            by,
        } => Op::Three {
            op,
            s,
            dst,
            src: read(frame, src),
            by,
        },
        Op::Rorx { s, dst, src, count } => Op::Rorx {
            s,
            dst,
            src: read(frame, src),
            count,
        },
        Op::Mulx { s, high, low, src } => Op::Mulx {
            s,
            high,
            low,
            src: read(frame, src),
        },
        Op::Cmov { cond, s, dst, src } => Op::Cmov {
            cond,
            s,
            dst,
            src: read(frame, src),
        },
        Op::FloatArith {
            op,
            f,
            dst,
            first,
            src,
        } => Op::FloatArith {
            op,
            f,
            dst,
            first,
            src: read_xm(frame, src),
        },
        Op::Fma { f, dst, first, src } => Op::Fma {
            f,
            dst,
            first,
            src: read_xm(frame, src),
        },
        Op::Ucomis { f, a, b } => Op::Ucomis {
            f,
            a,
            b: read_xm(frame, b),
        },
        Op::IntToFloat {
            f,
            s,
            dst,
            first,
            src,
        } => Op::IntToFloat {
            f,
            s,
            dst,
            first,
            src: read(frame, src),
        },
        Op::FloatToInt { f, s, dst, src } => Op::FloatToInt {
            f,
            s,
            dst,
            src: read_xm(frame, src),
        },
        Op::FloatToFloat {
            to,
            dst,
            first,
            src,
        } => Op::FloatToFloat {
            to,
            dst,
            first,
            src: read_xm(frame, src),
        },
        _ => op,
    }
}

pub fn inst(frame: Frame, sigs: &Signatures, inst: &Inst, is_clean: bool, out: &mut Code)
    requires { InstFits frame inst.now × Room out.old × CallFits sigs.now inst.now }
    ensures { Emitted sigs.now frame out.old out.new inst.now × Room out.new }
{
    match *inst {
        Inst::Nop | Inst::Havoc { .. } => {}
        Inst::Op { op } => push_op(out, placed(frame, op)),
        Inst::Move { dst, src } => {
            if !is_self_move(dst, src) {
                let op = move_op(place_of(frame, dst), place_of(frame, src)).unwrap();
                push_op(out, at_span(frame, op));
            }
        }
        Inst::Call { callee } => {
            if !steps::in_line(sigs, callee, out) {
                call_items(frame, sigs, callee, is_clean, out);
            }
        }
        Inst::Address { dst, at } => push(out, Item::Address { dst, at }),
    }
}

/// Registers stay in use across a call that is written in line, so nothing comes before it.
fn call_items(frame: Frame, sigs: &Signatures, callee: FnId, is_clean: bool, out: &mut Code)
    requires { (callee.id < FNS) × Room out.old }
    ensures { CallItems sigs.now out.old out.new callee × Room out.new }
{
    if sigs.of[callee.id as usize].in_line {
        push(out, Item::Call { callee });
    } else {
        call(frame, sigs, callee, is_clean, out);
    }
}

fn call(frame: Frame, sigs: &Signatures, callee: FnId, is_clean: bool, out: &mut Code)
    requires { (callee.id < FNS) × Room out.old }
    ensures { Called sigs.now out.old out.new callee × Room out.new }
{
    if !is_clean {
        frame.clear_upper(out);
    }
    if takes_pointer(sigs, callee) {
        push(out, Item::CallVia { callee });
    } else {
        push(out, Item::Call { callee });
    }
}

/// Whether the first word travels in r10, as only the pointer of a call through a pointer does.
/// Linking checks what the callee's code is.
fn takes_pointer(sigs: &Signatures, callee: FnId) -> bool {
    let params = sigs.of[callee.id as usize % FNS].params;
    let first = sigs.ats[params.first as usize % ATS];
    match first {
        At::Gpr { n } => params.len > 0 && n as u32 == R10.n,
        At::Xmm { .. } | At::Stack { .. } => false,
    }
}
