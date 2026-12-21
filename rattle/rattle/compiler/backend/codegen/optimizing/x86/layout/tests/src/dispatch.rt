// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far the arms of a loop copy the blocks that follow them.

use ids::{Case, FnId, Label, Run, Signatures};
use low_func::build;
use machine::Reg;
use wide_x64_low::{FIRST_VIRTUAL, Func, Term};
use x64::{AluOp, Imm, Op, RAX, Rm};
use x64_asm::{Code, Item};
use x64_layout::{Scratch, lay_out};
use x64_machine::X64;

const ARMS: u32 = 4;

/// The depth of a block in one loop.
const IN_LOOP: u8 = 3;

fn add(f: &mut Func, op: AluOp, value: i32) {
    let (dst, imm) = (Rm::Reg { reg: RAX }, Imm::I64 { value });
    build::push_op(f, Op::AluImm { op, dst, imm });
}

/// Each arm goes through two blocks to a jump through a table, which has one more way, out.
fn write(f: &mut Func) {
    let [entry, first, second, picks, exit] = [0, 1, 2, 3, 4].map(|id| Label { id });
    build::clear::<X64>(f, FnId { id: 0 }, 5 + ARMS as usize);
    f.nregs = FIRST_VIRTUAL;
    f.nxmms = FIRST_VIRTUAL;
    build::start(f, entry);
    build::end(f, entry, Term::Jmp { to: picks }, 1);
    build::start(f, first);
    add(f, AluOp::Add, 1);
    build::end(f, first, Term::Jmp { to: second }, IN_LOOP);
    build::start(f, second);
    add(f, AluOp::Xor, 9);
    build::end(f, second, Term::Jmp { to: picks }, IN_LOOP);
    build::start(f, picks);
    add(f, AluOp::And, ARMS as i32 - 1);
    for key in 0..ARMS + 1 {
        let (to, key) = (Label { id: exit.id + key }, key as u64);
        build::push_case(f, Case { key, to });
    }
    let table = Term::Table {
        index: RAX,
        base: Reg { n: 1 },
        target: Reg { n: 2 },
        cases: Run {
            first: 0,
            len: ARMS + 1,
        },
    };
    build::end(f, picks, table, IN_LOOP);
    build::start(f, exit);
    build::end(f, exit, Term::Ret, 1);
    for arm in 0..ARMS {
        let arm = Label { id: 5 + arm };
        build::start(f, arm);
        add(f, AluOp::Add, arm.id as i32);
        build::end(f, arm, Term::Jmp { to: first }, IN_LOOP);
    }
}

pub fn each_arm_jumps(f: &mut Func, sigs: &Signatures, code: &mut Code, s: &mut Scratch) -> bool {
    write(f);
    lay_out(f, sigs, code, s);
    let jumps = code.items[..code.nitems].iter().filter(|item| {
        matches!(item, Item::Inst { inst: x64::Inst::JmpTo { .. } })
    });
    jumps.count() >= ARMS as usize
}
