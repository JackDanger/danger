// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A store into the function's area, and a later one of a word that may hold anything.

use crate::Run;
use crate::lines::{at, branch, give, jump, load, local, open, set, store, stores_number, words};
use ids::FnId;
use machine::Width;
use mid::{Addr, Base, Cond, Func, Index, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::run;

const PLACE: Reg = Reg { id: 0 };

const FLAG: Reg = Reg { id: 1 };

const OWN: Addr = Addr {
    base: Base::Area,
    index: Index::None,
    disp: 8,
};

const NUMBER: u64 = 77;

/// What one arm of the branch between the two stores does.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Arm {
    Stores,
    Loads,
    Calls,
    Returns,
}

fn forgets(f: &mut Func, arm: Arm) {
    let entry = open(f, 2);
    f.area = 16;
    let (word, any) = (local(f), local(f));
    let (taken, join) = (build::label(f), build::label(f));
    set(f, word, imm(0));
    store(f, Width::W64, OWN, imm(NUMBER));
    branch(f, entry, words(Cond::Eq, FLAG, imm(0)), taken, join);
    build::start(f, taken);
    match arm {
        Arm::Stores | Arm::Returns => store(f, Width::W64, at(PLACE, 0), reg(FLAG)),
        Arm::Loads => load(f, Width::W64, word, at(PLACE, 0)),
        Arm::Calls => {
            let call = Inst::Call {
                callee: FnId { id: 1 },
                args: run::EMPTY,
                results: run::EMPTY,
            };
            build::push(f, call);
        }
    }
    match arm {
        Arm::Returns => give(f, taken, imm(1)),
        _ => jump(f, taken, join),
    }
    build::start(f, join);
    build::push(f, Inst::Havoc { dst: any });
    store(f, Width::W64, OWN, reg(any));
    give(f, join, reg(word));
}

/// The first store goes unless a way on may read it.
pub fn cases(r: &mut Run) {
    forgets(&mut r.f, Arm::Stores);
    assert!(!stores_number(r.simplified(false), NUMBER));
    for arm in [Arm::Loads, Arm::Calls, Arm::Returns] {
        forgets(&mut r.f, arm);
        assert!(stores_number(r.simplified(false), NUMBER));
    }
}
