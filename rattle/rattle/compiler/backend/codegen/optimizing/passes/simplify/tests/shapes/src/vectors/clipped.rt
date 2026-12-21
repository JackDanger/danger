// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector that a loop carries, of which each turn stores some low bits.

use crate::Run;
use crate::lines::{at, bin, branch, done, jump, load, local, open, set, store, words};
use crate::vectors::turned;
use ids::Class;
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Operand, Reg};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const FROM: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const TO: Reg = Reg { id: 2 };

/// `v ^= loaded` in each turn, which then stores `w` bits of one word.
fn clips(f: &mut Func, w: Width, word: usize) {
    let entry = open(f, 3);
    let mut v = [FROM; 4];
    for k in 0..4 {
        v[k] = build::fresh(f, Class::Float);
    }
    let at_now = local(f);
    let (round, after) = (build::label(f), build::label(f));
    set(f, v[0], imm(0));
    set(f, v[1], imm(0));
    set(f, at_now, reg(FROM));
    jump(f, entry, round);
    build::start(f, round);
    for k in 0..2 {
        load(f, Width::W64, v[2 + k], at(at_now, 8 * k as i32));
    }
    for k in 0..2 {
        let line = Inst::Lanes {
            op: turned::XOR,
            w: Width::W64,
            dst: v[k],
            lhs: reg(v[k]),
            rhs: reg(v[2 + k]),
        };
        build::push(f, line);
    }
    store(f, w, at(at_now, 0), reg(v[word]));
    bin(f, BinOp::Add, at_now, reg(at_now), imm(16));
    branch(f, round, words(Cond::Ult, at_now, reg(END)), round, after);
    build::start(f, after);
    store(f, Width::W64, at(TO, 0), reg(v[0]));
    store(f, Width::W64, at(TO, 8), reg(v[1]));
    done(f, after);
}

fn stores_from_half(f: &Func, width: Width) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Store {
            w,
            src: Operand::Reg { reg: word },
            ..
        } = f.insts[k]
            && w == width
            && matches!(f.classes[word.id as usize], Class::Low | Class::High)
        {
            return true;
        }
    }
    false
}

/// The words share a register, and selection stores no byte or two from half of one.
pub fn cases(r: &mut Run) {
    let before = r.lanes;
    lanes::add(&mut r.lanes, turned::XOR, Width::W64);
    for (w, from_half) in [(Width::W8, false), (Width::W16, false), (Width::W32, true)] {
        for word in 0..2 {
            clips(&mut r.f, w, word);
            let f = r.simplified(false);
            assert!(turned::has_pair(f));
            assert!(stores_from_half(f, w) == from_half);
        }
    }
    r.lanes = before;
}
