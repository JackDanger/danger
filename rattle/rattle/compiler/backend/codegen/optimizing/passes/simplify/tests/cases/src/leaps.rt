// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop whose counter takes long steps looks at its room before it counts its turns.

use crate::{report, simplified};
use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg, same};
use o3_passes::Tables;

fn bin(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
    let (s, lhs) = (Size::S64, reg(lhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn below(lhs: Reg, rhs: Operand) -> Test {
    let (cond, w, lhs) = (Cond::Ult, Width::W64, reg(lhs));
    Test::Int { cond, w, lhs, rhs }
}

/// Mixes the words that lie `step` bytes apart, and stops the program if the place would wrap.
fn mixes(f: &mut Func, step: u64) {
    build::clear(f);
    let [bytes, len, at, next, word, mixed] = [0; 6].map(|_| build::fresh(f, Class::Int));
    build::push_result(f, bytes);
    build::push_result(f, len);
    f.params = support::run::from(0, 2);
    let [entry, head, fits, body, stuck, after] = [0; 6].map(|_| build::label(f));
    build::start(f, entry);
    for dst in [at, mixed] {
        let src = imm(0);
        build::push(f, Inst::Move { dst, src });
    }
    build::end(f, entry, Term::Jump { to: head });

    build::start(f, head);
    let (test, yes, no) = (below(at, imm(0u64.wrapping_sub(step))), fits, stuck);
    build::end(f, head, Term::Branch { test, yes, no });
    build::start(f, fits);
    bin(f, BinOp::Add, next, at, imm(step));
    let (test, yes, no) = (below(next, reg(len)), body, after);
    build::end(f, fits, Term::Branch { test, yes, no });
    build::start(f, body);
    let addr = Addr {
        base: Base::Reg { reg: bytes },
        index: Index::Scaled {
            reg: at,
            scale: Scale::X1,
        },
        disp: 0,
    };
    let (w, dst) = (Width::W64, word);
    build::push(f, Inst::Load { w, dst, addr });
    bin(f, BinOp::Xor, mixed, mixed, reg(word));
    bin(f, BinOp::Mul, mixed, mixed, imm(77));
    let (dst, src) = (at, reg(next));
    build::push(f, Inst::Move { dst, src });
    build::end(f, body, Term::Jump { to: head });
    build::start(f, stuck);
    build::end(f, stuck, Term::Stuck);

    build::start(f, after);
    let start = f.noperands;
    build::push_operand(f, reg(mixed));
    let values = support::run::from(start, start + 1);
    build::end(f, after, Term::Return { values });
}

fn tests_for(f: &Func, room: u64) -> bool {
    f.blocks[..f.nblocks].iter().any(|block| match block.term {
        Term::Branch {
            test: Test::Int { rhs, .. },
            ..
        } => same(rhs, imm(room)),
        _ => false,
    })
}

pub fn run(t: &mut Tables) {
    mixes(t.function, 8);
    let holds = simplified(t, true) && tests_for(t.function, 32);
    report("a loop by words asks for four of them first", holds);
}
