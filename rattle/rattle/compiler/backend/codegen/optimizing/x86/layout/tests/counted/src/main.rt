// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of blocks whose counts are known.

use block_order::order::{Order, search};
use ids::{FnId, Label};
use low_func::build;
use wide_x64_low::{Func, Term};
use x64::{AluOp, Cond, Imm, Op, RAX, Rm};
use x64_machine::X64;

fn main() {
    show("no counts", &[]);
    show("the taken edge ran more", &[12, 12, 9, 12]);
    show("the other edge never ran", &[12, 12, 0, 12]);
    show("the taken edge never ran", &[12, 0, 12, 12]);
    show("too few", &[12, 12]);
}

/// The entry goes to one of two arms, which meet at a return.
fn show(name: &str, counts: &[u8]) {
    let f: &mut Func = zeroed();
    let order: &mut Order = zeroed();
    let (yes, no, join) = (Label { id: 1 }, Label { id: 2 }, Label { id: 3 });
    build::clear::<X64>(f, FnId { id: 0 }, 4);
    let cond = Cond::L;
    block(f, Label { id: 0 }, AluOp::Cmp, Term::Jcc { cond, yes, no });
    block(f, yes, AluOp::Add, Term::Jmp { to: join });
    block(f, no, AluOp::Sub, Term::Jmp { to: join });
    block(f, join, AluOp::Xor, Term::Ret);
    order.take_counts(counts);
    search::<X64>(f, order);
    let at = |k: usize| order.blocks[k].id;
    println!("{}: {} {} {} {}", name, at(0), at(1), at(2), at(3));
}

/// Too long to be copied in place of a jump.
fn block(f: &mut Func, label: Label, op: AluOp, end: Term) {
    build::start(f, label);
    for value in 2..10 {
        let (dst, imm) = (Rm::Reg { reg: RAX }, Imm::I64 { value });
        build::push_op(f, Op::AluImm { op, dst, imm });
    }
    build::end(f, label, end, 1);
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}
