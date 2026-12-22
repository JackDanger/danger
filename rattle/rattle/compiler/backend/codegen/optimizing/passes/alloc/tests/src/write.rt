// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Short names for writing a function of Low before allocation.

use ids::{Case, FnId, Label, Run};
use low_func::build;
use machine::{Reg, Width};
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64::{AluOp, Cond, Imm, Mem, Op, Rm};
use x64_convention::KEPT;
use x64_machine::X64;

/// The first register after those that hold the caller's values.
pub const FIRST: u32 = FIRST_VIRTUAL + KEPT.len() as u32;

/// Starts function 0, which has `count` registers from `FIRST` on.
pub fn open(f: &mut Func, nblocks: u32, count: u32) {
    build::clear::<X64>(f, FnId { id: 0 }, nblocks as usize);
    f.nregs = FIRST + count;
    f.nxmms = FIRST_VIRTUAL;
    start(f, 0);
    for k in 0..KEPT.len() {
        mov(f, FIRST_VIRTUAL + k as u32, KEPT[k]);
    }
}

pub fn start(f: &mut Func, block: u32) {
    build::start(f, Label { id: block });
}

fn gpr(n: u32) -> Loc {
    Loc::Gpr { reg: Reg { n } }
}

pub fn mov(f: &mut Func, dst: u32, src: u32) {
    let (dst, src) = (gpr(dst), gpr(src));
    build::push(f, Inst::Move { dst, src });
}

pub fn alu(f: &mut Func, op: AluOp, dst: u32, src: u32) {
    let src = Rm::Reg {
        reg: Reg { n: src },
    };
    let (w, dst) = (Width::W64, Reg { n: dst });
    build::push_op(f, Op::Alu { op, w, dst, src });
}

pub fn compare_behind(f: &mut Func, base: u32, value: i32) {
    let (base, op, imm) = (Reg { n: base }, AluOp::Cmp, Imm::I64 { value });
    let dst = Rm::Mem {
        mem: Mem::Base { base, disp: 0 },
    };
    build::push_op(f, Op::AluImm { op, dst, imm });
}

pub fn call(f: &mut Func, id: u32) {
    let callee = FnId { id };
    build::push(f, Inst::Call { callee });
}

pub fn ret(f: &mut Func, block: u32) {
    for k in 0..KEPT.len() {
        mov(f, KEPT[k], FIRST_VIRTUAL + k as u32);
    }
    build::end(f, Label { id: block }, Term::Ret, 0);
}

pub fn jmp(f: &mut Func, block: u32, to: u32, depth: u8) {
    let to = Label { id: to };
    build::end(f, Label { id: block }, Term::Jmp { to }, depth);
}

pub fn jne(f: &mut Func, block: u32, yes: u32, no: u32, depth: u8) {
    let (cond, yes, no) = (Cond::Ne, Label { id: yes }, Label { id: no });
    build::end(f, Label { id: block }, Term::Jcc { cond, yes, no }, depth);
}

/// Jumps to one of the blocks of `arms`, with the two registers after `index` as temporaries.
pub fn table(f: &mut Func, block: u32, index: u32, arms: Run, depth: u8) {
    let cases = Run {
        first: f.ncases as u32,
        len: arms.len,
    };
    for k in 0..arms.len {
        let to = Label { id: arms.first + k };
        build::push_case(f, Case { key: k as u64, to });
    }
    let term = Term::Table {
        index: Reg { n: index },
        base: Reg { n: index + 1 },
        target: Reg { n: index + 2 },
        cases,
    };
    build::end(f, Label { id: block }, term, depth);
}
