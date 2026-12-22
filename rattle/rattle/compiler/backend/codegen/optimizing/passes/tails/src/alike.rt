// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether two lines, or two ends, seem to do the same.

use equation_func::locs::same;
use low_pairs::{Paired, Pairs};
use wide_low::{Inst, Term};

fn agree(p: &Pairs) -> bool {
    let mut all = p.alike;
    for k in 0..p.nreads {
        let pair = p.reads[k % p.reads.len()];
        all &= same(pair.before, pair.after);
    }
    for k in 0..p.nwrites {
        let pair = p.writes[k % p.writes.len()];
        all &= same(pair.before, pair.after);
    }
    all
}

fn ops<M: Paired>(a: M::Op, b: M::Op) -> bool {
    if let Some(one) = M::constant(a) {
        return match M::constant(b) {
            Some(other) => one.dst.n == other.dst.n && one.value == other.value,
            None => false,
        };
    }
    let mut p = Pairs::new();
    M::pair(&mut p, a, b);
    agree(&p)
}

pub fn lines<M: Paired>(a: Inst<M::Op>, b: Inst<M::Op>) -> bool {
    match (a, b) {
        (Inst::Op { op }, Inst::Op { op: other }) => ops::<M>(op, other),
        (Inst::Move { dst, src }, Inst::Move { dst: to, src: from }) => {
            same(dst, to) && same(src, from)
        }
        (Inst::Call { callee }, Inst::Call { callee: other }) => callee.id == other.id,
        (Inst::Havoc { dst }, Inst::Havoc { dst: to }) => same(dst, to),
        (Inst::Address { dst, at }, Inst::Address { dst: to, at: byte }) => {
            dst.n == to.n && at == byte
        }
        _ => false,
    }
}

pub fn ends<M: Paired>(a: Term<M::Cond>, b: Term<M::Cond>) -> bool {
    match (a, b) {
        (Term::Ret, Term::Ret) | (Term::Trap, Term::Trap) => true,
        (Term::Jmp { to }, Term::Jmp { to: other }) => to.id == other.id,
        (
            Term::Jcc { cond, yes, no },
            Term::Jcc {
                cond: other,
                yes: taken,
                no: passed,
            },
        ) if yes.id == taken.id && no.id == passed.id => {
            let mut p = Pairs::new();
            M::pair_conds(&mut p, cond, other);
            agree(&p)
        }
        _ => false,
    }
}
