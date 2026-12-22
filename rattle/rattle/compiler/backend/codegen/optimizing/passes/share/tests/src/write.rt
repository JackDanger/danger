// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short names for writing a function of Low.

use ids::{FnId, Label};
use low_func::build;
use machine::{Reg, Size, Width};
use wide_low::Loc;
use wide_x64_low::{Func, Inst, Term};
use x64::{AluOp, Cond, Mem, Op, RSP, Rm};
use x64_machine::X64;

const GPRS: u32 = 48;

/// Starts function 0, whose general registers are numbered below `GPRS`.
pub fn open(f: &mut Func, nblocks: usize) {
    build::clear::<X64>(f, FnId { id: 0 }, nblocks);
    f.nregs = GPRS;
    f.nxmms = GPRS;
    f.outgoing = 2;
    build::start(f, Label { id: 0 });
}

fn gpr(n: u32) -> Loc {
    Loc::Gpr { reg: Reg { n } }
}

pub fn mov<O: Copy, C>(f: &mut wide_low::Func<O, C>, dst: u32, src: u32) {
    build::push(
        f,
        wide_low::Inst::Move {
            dst: gpr(dst),
            src: gpr(src),
        },
    );
}

pub fn alu(f: &mut Func, op: AluOp, dst: u32, src: u32) {
    alu_at(f, op, Width::W64, dst, src);
}

fn alu_at(f: &mut Func, op: AluOp, w: Width, dst: u32, src: u32) {
    build::push_op(
        f,
        Op::Alu {
            op,
            w,
            dst: Reg { n: dst },
            src: Rm::Reg {
                reg: Reg { n: src },
            },
        },
    );
}

pub fn frame_address(f: &mut Func, dst: u32) {
    build::push_op(
        f,
        Op::Lea {
            s: Size::S64,
            dst: Reg { n: dst },
            src: Mem::Base {
                base: RSP,
                disp: 128,
            },
        },
    );
}

pub fn answer(f: &mut Func, dst: u32) {
    build::push_op(
        f,
        Op::Set {
            cond: Cond::Ne,
            dst: Rm::Reg {
                reg: Reg { n: dst },
            },
        },
    );
}

pub fn havoc(f: &mut Func, dst: u32) {
    build::push(f, Inst::Havoc { dst: gpr(dst) });
}

pub fn call(f: &mut Func, id: u32) {
    build::push(
        f,
        Inst::Call {
            callee: FnId { id },
        },
    );
}

pub fn start<O, C>(f: &mut wide_low::Func<O, C>, block: u32) {
    build::start(f, Label { id: block });
}

pub fn ret<O, C: Copy>(f: &mut wide_low::Func<O, C>, block: u32) {
    build::end(f, Label { id: block }, wide_low::Term::Ret, 0);
}

/// Ends the block with a jump, and starts the one after it.
pub fn jmp(f: &mut Func, block: u32, to: u32) {
    build::end(
        f,
        Label { id: block },
        Term::Jmp {
            to: Label { id: to },
        },
        0,
    );
    build::start(f, Label { id: block + 1 });
}

pub fn jne(f: &mut Func, block: u32, yes: u32, no: u32) {
    build::end(
        f,
        Label { id: block },
        Term::Jcc {
            cond: Cond::Ne,
            yes: Label { id: yes },
            no: Label { id: no },
        },
        0,
    );
    build::start(f, Label { id: block + 1 });
}
