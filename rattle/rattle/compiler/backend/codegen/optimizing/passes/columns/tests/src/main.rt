// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A switch that only picks numbers becomes loads, and its near misses stay.

use columns::look_up_all;
use ids::{Case, Label, Run};
use mid::{Func, Inst, Otherwise, Term};
use mid_func::{build, shape};
use write::{COPY, FLAG, NEXT, block, imm, jump, write};

fn number(bits: u64) -> Inst {
    Inst::Move {
        dst: COPY,
        src: imm(bits),
    }
}

/// The keys 5, 6 and 7 go to the arms, and any other key to the return.
fn write_switch(f: &mut Func, last: Inst) {
    let other = Inst::Move {
        dst: NEXT,
        src: imm(0x1_0000),
    };
    let arms = [
        block(&[], jump(5)),
        block(&[number(0x11), other], jump(5)),
        block(&[number(0x22), Inst::Nop, other], jump(5)),
        block(&[last, other], jump(5)),
    ];
    write(f, &arms, COPY);

    let first = f.ncases as u32;
    for arm in 0..3 {
        let to = Label { id: 2 + arm };
        build::push_case(
            f,
            Case {
                key: 5 + arm as u64,
                to,
            },
        );
    }
    f.blocks[1].term = Term::Switch {
        on: FLAG,
        cases: Run { first, len: 3 },
        otherwise: Otherwise::Goto {
            to: Label { id: 5 },
        },
    };
    assert!(shape::fits(f));
}

fn has_switch(f: &Func) -> bool {
    matches!(f.blocks[1].term, Term::Switch { .. })
}

fn main() {
    let f: &mut Func = zeroed();
    // A column of bytes and a column of 32-bit words.
    let numbers = [0x33_2211, 0x1_0000_0001_0000, 0x1_0000, 0];

    write_switch(f, number(0x33));
    look_up_all(f, &numbers);
    expect(
        "the switch becomes a check and two loads",
        !has_switch(f) && f.nblocks == 8 && f.blocks[7].insts.len == 3 && shape::fits(f),
    );

    write_switch(f, number(0x34));
    look_up_all(f, &numbers);
    expect("a number that no column holds stays", has_switch(f));

    write_switch(f, Inst::Address { dst: COPY, at: 3 });
    look_up_all(f, &numbers);
    expect("an arm that names a symbol stays", has_switch(f));
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}

fn expect(claim: &str, holds: bool) {
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, claim);
    assert!(holds);
}
