// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value that may be anything, where it joins another.

use crate::Run;
use crate::lines::{at, branch, done, jump, load, local, open, set, store, words};
use machine::Width;
use mid::{Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// Stores a loaded word or any word, once or until a word in memory is 0.
fn joining(f: &mut Func, repeats: bool) {
    let entry = open(f, 1);
    let (any, flag, word) = (local(f), local(f), local(f));
    let (top, some, none) = (build::label(f), build::label(f), build::label(f));
    let (join, exit) = (build::label(f), build::label(f));
    build::push(f, Inst::Havoc { dst: any });
    jump(f, entry, top);
    build::start(f, top);
    load(f, Width::W64, flag, at(PLACE, 0));
    branch(f, top, words(Cond::Eq, flag, imm(1)), some, none);
    build::start(f, some);
    store(f, Width::W64, at(PLACE, 8), imm(2));
    load(f, Width::W64, word, at(flag, 0));
    jump(f, some, join);
    build::start(f, none);
    store(f, Width::W64, at(PLACE, 16), imm(3));
    set(f, word, reg(any));
    jump(f, none, join);
    build::start(f, join);
    store(f, Width::W64, at(PLACE, 24), reg(word));
    if repeats {
        branch(f, join, words(Cond::Ne, flag, imm(0)), top, exit);
    } else {
        jump(f, join, exit);
    }
    build::start(f, exit);
    done(f, exit);
}

fn has_havoc(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for k in insts.first..insts.first + insts.len {
            if let Inst::Havoc { .. } = f.insts[k as usize] {
                return true;
            }
        }
    }
    false
}

/// In a loop it becomes 0, so that no register holds it.
pub fn cases(r: &mut Run) {
    for repeats in [false, true] {
        joining(&mut r.f, repeats);
        assert!(has_havoc(r.simplified(false)) != repeats);
    }
}
