// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where `vzeroupper` stands, which frames are lowered and what is copied, which no proof sees.

mod dispatch;

use ids::{FnId, Label, Signatures};
use low_func::build;
use machine::Vreg;
use refusal::Outcome;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64::{Long, Mem, Op, RSP};
use x64_asm::{Code, Item};
use x64_layout::{Scratch, lay_out};
use x64_machine::X64;

const IN_LINE: FnId = FnId { id: 1 };

const ELSEWHERE: FnId = FnId { id: 2 };

/// The depth of a block in one loop.
const IN_LOOP: u8 = 3;

fn main() {
    let sigs: &mut Signatures = zeroed();
    sigs.of[IN_LINE.id as usize].in_line = true;
    let function: &mut Func = zeroed();
    write(function, &[IN_LINE, ELSEWHERE, ELSEWHERE, IN_LINE]);

    let code: &mut Code = zeroed();
    let scratch: &mut Scratch = zeroed();
    let outcome = lay_out(function, sigs, code, scratch);
    expect("it is laid out", matches!(outcome, Outcome::Ok));
    let cleared = cleared_before_calls(code);
    expect("a call in line keeps the upper halves", !cleared[0]);
    expect("the next real call clears them", cleared[1]);
    expect("once is enough", !cleared[2] && !cleared[3]);

    function.area = 64;
    lay_out(function, sigs, code, scratch);
    let plain = code.frame;
    let dst = Mem::Base { base: RSP, disp: 0 };
    let op = Long::Store {
        dst,
        src: Vreg { n: 0 },
    };
    function.insts[0] = Inst::Op {
        op: Op::Long { op },
    };
    lay_out(function, sigs, code, scratch);
    expect("a wide move in the frame leaves it", plain == code.frame);
    function.blocks[0].depth = IN_LOOP;
    lay_out(function, sigs, code, scratch);
    expect("one in a loop lowers it", plain < code.frame);

    function.area = 0;
    let is_copied = dispatch::each_arm_jumps(function, sigs, code, scratch);
    expect("each arm has its own jump through the table", is_copied);
}

/// An operation on 256 bits, and then the calls.
fn write(f: &mut Func, callees: &[FnId]) {
    let entry = Label { id: 0 };
    build::clear::<X64>(f, FnId { id: 0 }, 1);
    f.nregs = FIRST_VIRTUAL;
    f.nxmms = FIRST_VIRTUAL;
    build::start(f, entry);
    let (dst, src) = (Vreg { n: 0 }, Vreg { n: 1 });
    let op = Long::Move { dst, src };
    build::push_op(f, Op::Long { op });
    for callee in callees {
        build::push(f, Inst::Call { callee: *callee });
    }
    build::end(f, entry, Term::Ret, 0);
}

fn cleared_before_calls(code: &Code) -> Vec<bool> {
    let mut cleared = Vec::new();
    for k in 1..code.nitems {
        if let Item::Call { .. } = code.items[k] {
            cleared.push(matches!(
                code.items[k - 1],
                Item::Inst {
                    inst: x64::Inst::Vzeroupper
                }
            ));
        }
    }
    cleared
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
