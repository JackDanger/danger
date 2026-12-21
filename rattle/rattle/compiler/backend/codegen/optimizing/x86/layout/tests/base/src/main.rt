// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the frame's second base is set, and the order of the slots.

use ids::{FnId, Label, Signatures};
use low_func::build;
use machine::{Reg, Width};
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64::{Cond, Mem, Op, RAX, RBP, RSP};
use x64_layout::{apart, base};
use x64_machine::X64;

const SAVED: Reg = Reg { n: FIRST_VIRTUAL };

const BUSY: Reg = Reg {
    n: FIRST_VIRTUAL + 1,
};

const FAR: i32 = 600;

fn main() {
    let sigs: &mut Signatures = zeroed();
    let function: &mut Func = zeroed();
    write(function);
    base::plant(function, sigs, Some(RBP), zeroed());

    let (short, long) = (function.blocks[1].insts, function.blocks[2].insts);
    expect(
        "the short way sets no base",
        function.blocks[0].insts.len + short.len == 0,
    );
    let distance = base_in(function.insts[long.first as usize + 1]);
    expect("the base is set after the save", distance.is_some());
    let middle = distance.unwrap_or(0);
    expect(
        "it reaches the far words",
        middle - 128 <= FAR && FAR + 64 <= middle + 128,
    );

    apart::by_use(function, zeroed());
    let save = function.insts[long.first as usize];
    expect(
        "the most used slot comes first",
        matches!(save, Inst::Move { dst: Loc::Gpr { reg }, .. } if reg.n == BUSY.n),
    );
}

/// One way returns at once. The other saves `rbp`, and stores far into its area.
fn write(f: &mut Func) {
    let (entry, yes, no) = (Label { id: 0 }, Label { id: 1 }, Label { id: 2 });
    build::clear::<X64>(f, FnId { id: 0 }, 3);
    f.nregs = FIRST_VIRTUAL + 2;
    f.area = 1024;
    build::start(f, entry);
    let cond = Cond::Ne;
    build::end(f, entry, Term::Jcc { cond, yes, no }, 1);
    build::start(f, yes);
    build::end(f, yes, Term::Ret, 1);

    build::start(f, no);
    copy(f, SAVED, RBP);
    for word in 0..8 {
        let dst = Mem::Base {
            base: RSP,
            disp: FAR + 8 * word,
        };
        let (w, src) = (Width::W64, RAX);
        build::push_op(f, Op::Store { w, dst, src });
    }
    for _ in 0..3 {
        copy(f, BUSY, RAX);
    }
    copy(f, RBP, SAVED);
    build::end(f, no, Term::Ret, 1);
}

fn copy(f: &mut Func, dst: Reg, src: Reg) {
    let (dst, src) = (Loc::Gpr { reg: dst }, Loc::Gpr { reg: src });
    build::push(f, Inst::Move { dst, src });
}

fn base_in(inst: Inst) -> Option<i32> {
    match inst {
        Inst::Op {
            op:
                Op::Lea {
                    dst,
                    src: Mem::Base { disp, .. },
                    ..
                },
        } if dst.n == RBP.n => Some(disp),
        _ => None,
    }
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
