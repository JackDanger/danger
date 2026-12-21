// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Tests of an argument whose upper bits are unknown.
use crate::{report, simplified};
use ids::Class;
use machine::Width;
use mid::{Addr, Base, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const GIVEN: Reg = Reg { id: 0 };

/// Its low 32 bits, and those held at 128.
const LOW: Reg = Reg { id: 1 };

const HELD: Reg = Reg { id: 2 };

fn int(cond: Cond, w: Width, lhs: Reg, n: u64) -> Test {
    let (lhs, rhs) = (reg(lhs), imm(n));
    Test::Int { cond, w, lhs, rhs }
}

fn returns(f: &mut Func, value: Operand) -> Term {
    let first = f.noperands;
    build::push_operand(f, value);
    let values = support::run::from(first, first + 1);
    Term::Return { values }
}

/// Gives 0 unless `asked` holds, and then traps unless `needed` does.
fn guarded(f: &mut Func, asked: Test, needed: Test) {
    build::clear(f);
    let [src, low, held] = [0; 3].map(|_| build::fresh(f, Class::Int));
    build::push_result(f, src);
    f.params = support::run::from(0, 1);
    let [entry, next, other, end, trap] = [0; 5].map(|_| build::label(f));
    build::start(f, entry);
    let (from, dst) = (Width::W32, low);
    build::push(f, Inst::Zext { from, dst, src });
    let (test, dst) = (int(Cond::Ult, Width::W32, LOW, 128), held);
    let (yes, no) = (reg(LOW), imm(128));
    build::push(f, Inst::Select { test, dst, yes, no });
    for (at, test, yes, no) in [(entry, asked, next, other), (next, needed, end, trap)] {
        build::end(f, at, Term::Branch { test, yes, no });
        build::start(f, yes);
    }
    let term = returns(f, reg(GIVEN));
    build::end(f, end, term);
    build::start(f, other);
    let term = returns(f, imm(0));
    build::end(f, other, term);
    build::start(f, trap);
    let (base, index) = (Base::Reg { reg: GIVEN }, Index::None);
    let (w, addr, src) = (
        Width::W64,
        Addr {
            base,
            index,
            disp: 0,
        },
        imm(1),
    );
    build::push(f, Inst::Store { w, addr, src });
    build::end(f, trap, Term::Stuck);
}

fn check(t: &mut Tables, name: &str, traps: bool) {
    let is_done = simplified(t, false);
    let f = &t.function;
    let mut blocks = f.blocks[..f.nblocks].iter();
    let found = blocks.any(|block| matches!(block.term, Term::Stuck));
    report(name, is_done && found == traps);
}

pub fn run(t: &mut Tables) {
    let small = int(Cond::Ult, Width::W32, LOW, 10);
    for (name, len, traps) in [
        ("a test of an argument bounds its extension", 10, false),
        ("no further than it asks", 9, true),
    ] {
        guarded(t.function, small, int(Cond::Ult, Width::W64, LOW, len));
        check(t, name, traps);
    }

    let is_free = int(Cond::Ult, Width::W8, HELD, 128);
    for (name, len, traps) in [
        ("a word that is not held at a limit is below it", 128, false),
        ("and may come just below", 127, true),
    ] {
        guarded(t.function, is_free, int(Cond::Ult, Width::W64, LOW, len));
        check(t, name, traps);
    }
}
