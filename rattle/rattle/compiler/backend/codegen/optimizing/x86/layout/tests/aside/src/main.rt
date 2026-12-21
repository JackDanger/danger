// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which arms come after the rest of the function.

use block_order::order::{Order, search};
use ids::{FnId, Label};
use low_func::build;
use wide_x64_low::{Func, Term};
use x64::{AluOp, Cond, Imm, Op, RAX, Rm};
use x64_machine::X64;

const ARM: Label = Label { id: 1 };

fn main() {
    expect("past a limit", is_last(Imm::I64 { value: 255 }, false, 1));
    expect(
        "past a small number",
        !is_last(Imm::I64 { value: 3 }, false, 1),
    );
    expect("past a character", !is_last(Imm::I8 { bits: 48 }, false, 1));
    expect(
        "outside a range",
        !is_last(Imm::I64 { value: 255 }, true, 1),
    );
    expect("out of a loop", !is_last(Imm::I64 { value: 255 }, false, 3));
}

/// The entry skips the arm if `rax` is below the number. A second test and two returns follow.
fn is_last(imm: Imm, offsets: bool, depth: u8) -> bool {
    let f: &mut Func = zeroed();
    let order: &mut Order = zeroed();
    let (entry, join) = (Label { id: 0 }, Label { id: 2 });
    let (yes, no) = (Label { id: 3 }, Label { id: 4 });
    build::clear::<X64>(f, FnId { id: 0 }, 5);
    build::start(f, entry);
    if offsets {
        on_rax(f, AluOp::Sub, Imm::I64 { value: 1000 });
    }
    on_rax(f, AluOp::Cmp, imm);
    let guards = Term::Jcc {
        cond: Cond::B,
        yes: join,
        no: ARM,
    };
    build::end(f, entry, guards, depth);
    build::start(f, ARM);
    on_rax(f, AluOp::Add, Imm::I64 { value: 1 });
    build::end(f, ARM, Term::Jmp { to: join }, 1);
    build::start(f, join);
    on_rax(f, AluOp::Cmp, Imm::I64 { value: 2 });
    build::end(
        f,
        join,
        Term::Jcc {
            cond: Cond::L,
            yes,
            no,
        },
        depth,
    );
    for end in [yes, no] {
        build::start(f, end);
        on_rax(f, AluOp::Add, Imm::I64 { value: 2 });
        build::end(f, end, Term::Ret, 1);
    }
    search::<X64>(f, order);
    order.blocks[order.len - 1].id == ARM.id
}

fn on_rax(f: &mut Func, op: AluOp, imm: Imm) {
    let dst = Rm::Reg { reg: RAX };
    build::push_op(f, Op::AluImm { op, dst, imm });
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
