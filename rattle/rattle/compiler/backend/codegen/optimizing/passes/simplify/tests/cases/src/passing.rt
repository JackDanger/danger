// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A load that one way needs, with a store before the test.
use crate::{report, simplified};
use ids::Class;
use machine::Width;
use mid::{Addr, Base, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

fn beside(base: Reg, disp: i32) -> Addr {
    let (base, index) = (Base::Reg { reg: base }, Index::None);
    Addr { base, index, disp }
}

fn returns(f: &mut Func, value: Operand) -> Term {
    let first = f.noperands;
    build::push_operand(f, value);
    let values = support::run::from(first, first + 1);
    Term::Return { values }
}

/// Loads a word, stores one so far from it or from another address, and uses the first on one way.
fn stores_at(f: &mut Func, disp: i32, is_near: bool) {
    build::clear(f);
    let [place, asked, dst] = [0; 3].map(|_| build::fresh(f, Class::Int));
    build::push_result(f, place);
    build::push_result(f, asked);
    f.params = support::run::from(0, 2);
    let [entry, yes, no] = [0; 3].map(|_| build::label(f));
    build::start(f, entry);
    let (w, addr) = (Width::W64, beside(place, 0));
    build::push(f, Inst::Load { w, dst, addr });
    let base = if is_near { place } else { asked };
    let (addr, src) = (beside(base, disp), reg(asked));
    build::push(f, Inst::Store { w, addr, src });
    let (cond, lhs, rhs) = (Cond::Eq, reg(asked), imm(7));
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, entry, Term::Branch { test, yes, no });
    build::start(f, yes);
    let (addr, src) = (beside(place, 64), reg(dst));
    build::push(f, Inst::Store { w, addr, src });
    for way in [yes, no] {
        let term = returns(f, imm(0));
        build::end(f, way, term);
        if way.id == yes.id {
            build::start(f, no);
        }
    }
}

fn loads_first(f: &Func) -> bool {
    let rows = f.blocks[0].insts;
    let mut lines = f.insts[rows.first as usize..][..rows.len as usize].iter();
    lines.any(|line| matches!(line, Inst::Load { .. }))
}

pub fn run(t: &mut Tables) {
    for (name, disp, is_near, stays) in [
        ("a load waits past a store beside it", 8, true, false),
        ("and not past one to its last byte", 7, true, true),
        ("nor past one by another address", 8, false, true),
    ] {
        stores_at(t.function, disp, is_near);
        let is_done = simplified(t, false);
        report(name, is_done && loads_first(t.function) == stays);
    }
}
