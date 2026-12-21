// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads that go into the operation that reads them, and copies, in Low written by hand.

use ids::{FnId, Label};
use low_func::build;
use machine::{Reg, Size, Vreg, Width};
use o3_passes::Tables;
use refusal::Outcome;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64::{Cond, LaneOp, Long, Mem, Op, PackedOp, Whole, Xm};

const ADD: Whole = Whole::Lanes {
    op: LaneOp::Add,
    w: Width::W32,
};

fn at(base: u32, disp: i32) -> Mem {
    let base = Reg { n: base };
    Mem::Base { base, disp }
}

/// A loop that adds `halves` times 16 bytes to as many. With `stores`, a byte is written between
/// each load and its reader.
fn adds(f: &mut Func, halves: i32, stores: bool) {
    let (entry, turn, after) = (Label { id: 0 }, Label { id: 1 }, Label { id: 2 });
    build::empty(f, FIRST_VIRTUAL, FnId { id: 0 }, 3);
    build::start(f, entry);
    build::end(f, entry, Term::Jmp { to: turn }, 0);
    build::start(f, turn);
    let mut sums = Vec::new();
    for k in 0..halves {
        let (first, xmm, dst) = (
            build::fresh_xmm(f),
            build::fresh_xmm(f),
            build::fresh_xmm(f),
        );
        let src = at(6, 16 * k);
        build::push_op(f, Op::VecLoad { dst: first, src });
        let src = at(7, 16 * k);
        build::push_op(f, Op::VecLoad { dst: xmm, src });
        if stores {
            let (w, dst, src) = (Width::W8, at(2, 0), Reg { n: 1 });
            build::push_op(f, Op::Store { w, dst, src });
        }
        let (by, src) = (ADD, Xm::Xmm { xmm });
        let sum = Op::Vector {
            by,
            dst,
            first,
            src,
        };
        build::push_op(f, sum);
        sums.push(dst);
    }
    for k in 0..halves {
        let (dst, src) = (at(6, 16 * k), sums[k as usize]);
        build::push_op(f, Op::VecStore { dst, src });
    }
    let (cond, yes, no) = (Cond::Ne, turn, after);
    build::end(f, turn, Term::Jcc { cond, yes, no }, 1);
    build::start(f, after);
    build::end(f, after, Term::Ret, 0);
}

/// A loop that adds each of `words` words from outside to 32 bytes.
fn adds_words(f: &mut Func, words: i32) {
    let (entry, turn, after) = (Label { id: 0 }, Label { id: 1 }, Label { id: 2 });
    build::empty(f, FIRST_VIRTUAL, FnId { id: 0 }, 3);
    build::start(f, entry);
    let mut kept = Vec::new();
    for k in 0..words {
        let (dst, src) = (build::fresh_xmm(f), at(7, 32 * k));
        build::push_op(f, Op::VecLoad { dst, src });
        kept.push(dst);
    }
    build::end(f, entry, Term::Jmp { to: turn }, 0);
    build::start(f, turn);
    let mut sums = Vec::new();
    for half in 0..2 * words {
        let (first, dst) = (build::fresh_xmm(f), build::fresh_xmm(f));
        let src = at(6, 16 * half);
        build::push_op(f, Op::VecLoad { dst: first, src });
        let xmm = kept[half as usize / 2];
        let (by, src) = (ADD, Xm::Xmm { xmm });
        let sum = Op::Vector {
            by,
            dst,
            first,
            src,
        };
        build::push_op(f, sum);
        sums.push(dst);
        if half % 2 == 1 {
            for (k, src) in sums.drain(..).enumerate() {
                let dst = at(6, 16 * (half - 1 + k as i32));
                build::push_op(f, Op::VecStore { dst, src });
            }
        }
    }
    let (cond, yes, no) = (Cond::Ne, turn, after);
    build::end(f, turn, Term::Jcc { cond, yes, no }, 1);
    build::start(f, after);
    build::end(f, after, Term::Ret, 0);
}

/// Whether the loop's rows were joined, with no word joined in it.
fn words_case(t: &mut Tables, name: &str, words: i32) {
    let back = &mut t.back;
    adds_words(&mut back.selected, words);
    let outcome = x64_double::double(
        &mut back.selected,
        &mut back.spare,
        t.signatures,
        &mut back.double,
    );
    let rows = back.selected.blocks[1].insts;
    let (mut sums, mut joins) = (0, 0);
    for row in rows.first..rows.first + rows.len {
        if let Inst::Op {
            op: Op::Long { op },
        } = back.selected.insts[row as usize]
        {
            sums += matches!(op, Long::Vector { .. }) as i32;
            joins += matches!(op, Long::Insert { .. }) as i32;
        }
    }
    let holds = matches!(outcome, Outcome::Ok) && sums == words && joins == 0;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn on_halves(f: &mut Func, op: LaneOp, dst: Vreg, first: Vreg, xmm: Vreg) {
    let (w, src) = (Width::W32, Xm::Xmm { xmm });
    let by = Whole::Lanes { op, w };
    let line = Op::Vector {
        by,
        dst,
        first,
        src,
    };
    build::push_op(f, line);
}

/// A loop with no access, which shuffles a number in this order, adds two words to it, and adds up
/// the squares.
fn squares(f: &mut Func, order: u8) {
    let (entry, turn, after) = (Label { id: 0 }, Label { id: 1 }, Label { id: 2 });
    build::empty(f, FIRST_VIRTUAL, FnId { id: 0 }, 3);
    build::start(f, entry);
    let mut held = Vec::new();
    for k in 0..4 {
        let (dst, src) = (build::fresh_xmm(f), at(7, 64 * k));
        build::push_op(f, Op::VecLoad { dst, src });
        held.push(dst);
    }
    build::end(f, entry, Term::Jmp { to: turn }, 0);
    build::start(f, turn);
    let (number, all) = (build::fresh_xmm(f), build::fresh_xmm(f));
    let (s, dst, src) = (Size::S64, number, Reg { n: 1 });
    build::push_op(f, Op::ToXmm { s, dst, src });
    let (dst, src) = (all, number);
    build::push_op(f, Op::Pshufd { dst, src, order });
    let made = [0; 4].map(|_| build::fresh_xmm(f));
    for k in 0..2 {
        on_halves(f, LaneOp::Add, made[k], all, held[k]);
    }
    for k in 0..2 {
        on_halves(f, LaneOp::Mul, made[2 + k], made[k], made[k]);
    }
    for k in 2..4 {
        on_halves(f, LaneOp::Add, held[k], held[k], made[k]);
    }
    let (cond, yes, no) = (Cond::Ne, turn, after);
    build::end(f, turn, Term::Jcc { cond, yes, no }, 1);
    build::start(f, after);
    for k in 2..4 {
        let (dst, src) = (at(7, 64 * k), held[k as usize]);
        build::push_op(f, Op::VecStore { dst, src });
    }
    build::end(f, after, Term::Ret, 0);
}

fn squares_case(t: &mut Tables, name: &str, order: u8, wanted: u32) {
    let back = &mut t.back;
    squares(&mut back.selected, order);
    let outcome = x64_double::double(
        &mut back.selected,
        &mut back.spare,
        t.signatures,
        &mut back.double,
    );
    let mut joined = 0;
    for row in 0..back.selected.ninsts {
        if let Inst::Op {
            op: Op::Long { op },
        } = back.selected.insts[row]
        {
            joined += matches!(op, Long::Vector { .. }) as u32;
        }
    }
    let holds = matches!(outcome, Outcome::Ok) && joined == wanted;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

/// One block that copies `pieces` times 16 bytes.
fn copies(f: &mut Func, pieces: i32) {
    let entry = Label { id: 0 };
    build::empty(f, FIRST_VIRTUAL, FnId { id: 0 }, 1);
    build::start(f, entry);
    let mut held = Vec::new();
    for k in 0..pieces {
        let (dst, src) = (build::fresh_xmm(f), at(6, 16 * k));
        build::push_op(f, Op::VecLoad { dst, src });
        held.push(dst);
    }
    for k in 0..pieces {
        let (dst, src) = (at(7, 16 * k), held[k as usize]);
        build::push_op(f, Op::VecStore { dst, src });
    }
    build::end(f, entry, Term::Ret, 0);
}

fn copy_case(t: &mut Tables, name: &str, pieces: i32, wanted: usize) {
    let back = &mut t.back;
    copies(&mut back.selected, pieces);
    let outcome = x64_double::double(
        &mut back.selected,
        &mut back.spare,
        t.signatures,
        &mut back.double,
    );
    let holds = matches!(outcome, Outcome::Ok) && back.selected.ninsts == wanted;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

/// Whether a block with one call and this end counts as one that calls.
fn call_case(t: &mut Tables, name: &str, end: Term, wanted: bool) {
    let (f, entry) = (&mut t.back.selected, Label { id: 0 });
    build::empty(f, FIRST_VIRTUAL, FnId { id: 0 }, 1);
    build::start(f, entry);
    let callee = FnId { id: 1 };
    build::push(f, Inst::Call { callee });
    build::end(f, entry, end, 0);
    let holds = x64_double::cost::calls_and_goes_on(f) == wanted;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn reads_memory(inst: Inst, long: bool) -> bool {
    match inst {
        Inst::Op {
            op: Op::Vector {
                src: Xm::Mem { .. },
                ..
            },
        } => !long,
        Inst::Op {
            op: Op::Long {
                op: Long::Vector {
                    src: Xm::Mem { .. },
                    ..
                },
            },
        } => long,
        _ => false,
    }
}

fn case(t: &mut Tables, name: &str, halves: i32, stores: bool, wanted: u32) {
    let back = &mut t.back;
    adds(&mut back.selected, halves, stores);
    let outcome = x64_double::double(
        &mut back.selected,
        &mut back.spare,
        t.signatures,
        &mut back.double,
    );
    let mut count = 0;
    for row in 0..back.selected.ninsts {
        count += reads_memory(back.selected.insts[row], halves == 2) as u32;
    }
    let holds = matches!(outcome, Outcome::Ok) && count == wanted;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn lanes(f: &mut Func, op: LaneOp, w: Width, first: Vreg, xmm: Vreg) -> Vreg {
    let (by, dst, src) = (Whole::Lanes { op, w }, build::fresh_xmm(f), Xm::Xmm { xmm });
    let line = Op::Vector {
        by,
        dst,
        first,
        src,
    };
    build::push_op(f, line);
    dst
}

/// A loop that widens bytes twice with a zero, which a pair of other rows reads as well. The zero
/// is made in row 0.
fn widens(f: &mut Func) {
    let (entry, turn, after) = (Label { id: 0 }, Label { id: 1 }, Label { id: 2 });
    build::empty(f, FIRST_VIRTUAL, FnId { id: 0 }, 3);
    build::start(f, entry);
    build::end(f, entry, Term::Jmp { to: turn }, 0);
    build::start(f, turn);
    let (zero, xmm) = (build::fresh_xmm(f), Vreg { n: 0 });
    let op = PackedOp::Xorps;
    let clear = Op::Vector {
        by: Whole::Packed { op },
        dst: zero,
        first: xmm,
        src: Xm::Xmm { xmm },
    };
    build::push_op(f, clear);
    let bytes = [build::fresh_xmm(f), build::fresh_xmm(f)];
    for k in 0..2 {
        let (dst, src) = (bytes[k as usize], at(7, 16 * k));
        build::push_op(f, Op::VecLoad { dst, src });
    }
    for k in 0..2 {
        let (dst, src) = (at(2, 16 * k), bytes[k as usize]);
        build::push_op(f, Op::VecStore { dst, src });
    }
    let halves = lanes(f, LaneOp::UnpackLow, Width::W8, bytes[0], zero);
    let low = lanes(f, LaneOp::UnpackLow, Width::W16, halves, zero);
    let high = lanes(f, LaneOp::UnpackHigh, Width::W16, halves, zero);
    let mut sums = Vec::new();
    for (k, wide) in [(0, low), (1, high)] {
        let (dst, src) = (build::fresh_xmm(f), at(6, 16 * k));
        build::push_op(f, Op::VecLoad { dst, src });
        let most = lanes(f, LaneOp::MaxSigned, Width::W32, dst, zero);
        sums.push(lanes(f, LaneOp::Add, Width::W32, most, wide));
    }
    for k in 0..2 {
        let (dst, src) = (at(6, 16 * k), sums[k as usize]);
        build::push_op(f, Op::VecStore { dst, src });
    }
    let (cond, yes, no) = (Cond::Ne, turn, after);
    build::end(f, turn, Term::Jcc { cond, yes, no }, 1);
    build::start(f, after);
    build::end(f, after, Term::Ret, 0);
}

/// How many rows widen once and how many twice, after an earlier function in which each register
/// was written so many times, last in row 0.
fn widened_after(t: &mut Tables, written: u32) -> (u32, u32) {
    let back = &mut t.back;
    back.double.defs.fill(written);
    back.double.last.fill(0);
    widens(&mut back.selected);
    let outcome = x64_double::double(
        &mut back.selected,
        &mut back.spare,
        t.signatures,
        &mut back.double,
    );
    let (mut once, mut twice) = (0, 0);
    for row in 0..back.selected.ninsts {
        if let Inst::Op {
            op: Op::Long { op },
        } = back.selected.insts[row]
        {
            once += matches!(op, Long::Widen { .. }) as u32;
            twice += matches!(op, Long::Grow { .. }) as u32;
        }
    }
    if matches!(outcome, Outcome::Ok) {
        (once, twice)
    } else {
        (0, 0)
    }
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "a load of 128 bits goes in", 1, false, 1);
        case(t, "a load of 256 bits goes in", 2, false, 1);
        case(t, "a load before a store stays", 1, true, 0);
        words_case(t, "a loop joins none of 100 words", 100);
        squares_case(t, "sums with a number in all lanes are joined", 0x44, 3);
        squares_case(t, "sums with another shuffle are not", 0x4e, 0);
        copy_case(t, "64 bytes go in two steps", 4, 4);
        copy_case(t, "32 bytes stay in two steps", 2, 4);
        call_case(t, "a call before a return counts", Term::Ret, true);
        call_case(t, "a call before a trap doesn't", Term::Trap, false);
        let (fresh, used) = (widened_after(t, 0), widened_after(t, 1));
        let holds = fresh == used && fresh != (0, 0);
        let name = "an earlier function leaves no trace";
        println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
    }
}
