// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test for equal numbers of 128 bits and one for their order, in Mid written by hand.

use ids::Class;
use machine::Width;
use mid::{Addr, Base, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const LOW: [Reg; 2] = [Reg { id: 0 }, Reg { id: 1 }];

const HIGH: [Reg; 2] = [Reg { id: 2 }, Reg { id: 3 }];

const OTHER: [Reg; 2] = [Reg { id: 2 }, Reg { id: 4 }];

const PICKED: [Reg; 2] = [Reg { id: 5 }, Reg { id: 6 }];

fn compared(cond: Cond, of: [Reg; 2]) -> Test {
    let (w, lhs, rhs) = (Width::W64, reg(of[0]), reg(of[1]));
    Test::Int { cond, w, lhs, rhs }
}

fn flag(f: &mut Func, cond: Cond, of: [Reg; 2]) -> Operand {
    let (test, dst) = (compared(cond, of), build::fresh(f, Class::Int));
    build::push(f, Inst::Set { test, dst });
    reg(dst)
}

fn pick(f: &mut Func, test: Test, yes: Operand, no: Operand) -> Operand {
    let dst = build::fresh(f, Class::Int);
    build::push(f, Inst::Select { test, dst, yes, no });
    reg(dst)
}

fn is_set(lhs: Operand) -> Test {
    let (cond, w, rhs) = (Cond::Ne, Width::W8, imm(0));
    Test::Int { cond, w, lhs, rhs }
}

/// The tests for less, and for equal with these upper words.
fn tests(f: &mut Func, order: Cond, upper: [Reg; 2]) -> (Test, Test) {
    let (tie, apart) = (flag(f, Cond::Ult, LOW), flag(f, order, HIGH));
    let less = pick(f, compared(Cond::Eq, HIGH), tie, apart);
    let tie = flag(f, Cond::Eq, LOW);
    let equal = pick(f, compared(Cond::Eq, upper), tie, imm(0));
    (is_set(less), is_set(equal))
}

fn give(f: &mut Func, value: Operand) -> Term {
    let first = f.noperands;
    build::push_operand(f, value);
    let values = support::run::from(first, first + 1);
    Term::Return { values }
}

#[derive(Clone, Copy)]
enum Form {
    Selects,
    Branches,
}

/// Equal numbers go the way of lesser ones if `or_equal`.
fn write(f: &mut Func, form: Form, or_equal: bool, order: Cond, upper: [Reg; 2]) {
    build::clear(f);
    for _ in 0..7 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 7);
    let [entry, second, below, rest] = [0; 4].map(|_| build::label(f));
    build::start(f, entry);
    let (less, equal) = tests(f, order, upper);
    let [a, b] = PICKED.map(reg);
    if let Form::Selects = form {
        let inner = pick(f, less, a, b);
        let value = pick(f, equal, if or_equal { a } else { b }, inner);
        let end = give(f, value);
        build::end(f, entry, end);
    } else {
        let (test, yes, no) = (equal, if or_equal { below } else { rest }, second);
        build::end(f, entry, Term::Branch { test, yes, no });
    }
    build::start(f, second);
    let (test, yes, no) = (less, below, rest);
    build::end(f, second, Term::Branch { test, yes, no });

    build::start(f, below);
    let (base, index) = (Base::Reg { reg: PICKED[0] }, Index::None);
    let (w, src, disp) = (Width::W64, b, 0);
    let addr = Addr { base, index, disp };
    build::push(f, Inst::Store { w, addr, src });
    let end = give(f, a);
    build::end(f, below, end);

    build::start(f, rest);
    let end = give(f, b);
    build::end(f, rest, end);
}

fn case(t: &mut Tables, name: &str, form: Form, or_equal: bool, order: Cond, upper: [Reg; 2]) {
    write(t.function, form, or_equal, order, upper);
    let effort = Effort {
        unrolls: false,
        vectorizes: false,
        parts_exits: false,
        unroll_growth: 0,
    };
    let outcome = simplify(
        t.function,
        t.middle.spare,
        t.middle.saved,
        t.middle.simplify,
        t.equations,
        effort,
        x64_select::lane_set(),
    );
    let f = &*t.function;
    let (mut flags, mut selects, mut branches) = (0, 0, 0);
    for block in &f.blocks[..f.nblocks] {
        let first = block.insts.first as usize;
        for line in &f.insts[first..first + block.insts.len as usize] {
            flags += matches!(line, Inst::Set { .. }) as u32;
            selects += matches!(line, Inst::Select { .. }) as u32;
        }
        branches += matches!(block.term, Term::Branch { .. }) as u32;
    }
    if let Outcome::Ok = outcome {
        println!("{}: {} flags, {} selects, {} branches", name, flags, selects, branches);
    }
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        for (name, form) in [("selects", Form::Selects), ("branches", Form::Branches)] {
            println!("by {}", name);
            case(t, "less", form, false, Cond::Ult, HIGH);
            case(t, "less or equal", form, true, Cond::Ult, HIGH);
            case(t, "less, signed", form, false, Cond::Slt, HIGH);
            case(t, "less or equal, signed", form, true, Cond::Slt, HIGH);
            case(t, "other upper words", form, false, Cond::Ult, OTHER);
        }
    }
}
