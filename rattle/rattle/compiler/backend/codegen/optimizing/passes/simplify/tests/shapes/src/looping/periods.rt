// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A loop that reads a short table round and round reads each place by itself.
use crate::Run;
use crate::lines::{at, bin, branch, done, jump, load, local, open, set, store, words};
use machine::{Scale, Width};
use mid::{Addr, BinOp, Cond, Func, Index, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const KEY: i32 = 64;

fn nth(base: Addr, place: Reg) -> Addr {
    let (reg, scale) = (place, Scale::X1);
    let index = Index::Scaled { reg, scale };
    Addr { index, ..base }
}

fn masks(f: &mut Func, start: u64) {
    let entry = open(f, 3);
    let (head, turn, after) = (build::label(f), build::label(f), build::label(f));
    let (count, place, key, byte) = (local(f), local(f), local(f), local(f));
    set(f, count, imm(start));
    jump(f, entry, head);
    build::start(f, head);
    branch(
        f,
        head,
        words(Cond::Ult, count, reg(Reg { id: 1 })),
        turn,
        after,
    );
    build::start(f, turn);
    bin(f, BinOp::And, place, reg(count), imm(7));
    load(f, Width::W8, key, nth(at(Reg { id: 2 }, KEY), place));
    load(f, Width::W8, byte, nth(at(Reg { id: 0 }, 0), count));
    bin(f, BinOp::Xor, byte, reg(byte), reg(key));
    store(f, Width::W8, nth(at(Reg { id: 0 }, 0), count), reg(byte));
    bin(f, BinOp::Add, count, reg(count), imm(1));
    jump(f, turn, head);
    build::start(f, after);
    done(f, after);
}

fn reads_one_place(f: &Func) -> bool {
    for row in 0..f.ninsts {
        if let Inst::Load { addr, .. } = f.insts[row] {
            if matches!(addr.index, Index::None) && addr.disp >= KEY {
                return true;
            }
        }
    }
    false
}

pub fn cases(r: &mut Run) {
    masks(&mut r.f, 0);
    assert!(reads_one_place(r.simplified(true)));
    masks(&mut r.f, 3);
    assert!(!reads_one_place(r.simplified(true)));
}
