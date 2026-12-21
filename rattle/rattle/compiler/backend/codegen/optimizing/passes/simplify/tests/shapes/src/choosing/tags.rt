// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variant's number that a select counts from a tag: what is asked of it is asked of the tag.

use crate::Run;
use crate::lines::{at, branch, done, load, local, open, selects, store, tests_of, words};
use ids::{Case, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Otherwise, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const FIRST_TAG: u64 = 40;

const VARIANTS: u64 = 6;

/// The number of the variant whose tag is the byte at `PLACE`, or `rest` where it is no tag.
fn number(f: &mut Func, rest: u64) -> Reg {
    let (tag, moved, src, dst) = (local(f), local(f), local(f), local(f));
    load(f, Width::W8, tag, at(PLACE, 0));
    let less = Inst::Bin {
        op: BinOp::Sub,
        s: Size::S32,
        dst: moved,
        lhs: reg(tag),
        rhs: imm(FIRST_TAG),
    };
    build::push(f, less);
    let from = Width::W8;
    build::push(
        f,
        Inst::Zext {
            from,
            dst: src,
            src: moved,
        },
    );
    let test = words(Cond::Ult, src, imm(VARIANTS));
    let (yes, no) = (reg(src), imm(rest));
    build::push(f, Inst::Select { test, dst, yes, no });
    dst
}

/// A block that stores the number.
fn arm(f: &mut Func, label: Label, bits: u64) {
    build::start(f, label);
    store(f, Width::W64, at(PLACE, 8), imm(bits));
    done(f, label);
}

fn asks(f: &mut Func, rest: u64, cond: Cond, n: u64) {
    let entry = open(f, 1);
    let variant = number(f, rest);
    let (yes, no) = (build::label(f), build::label(f));
    branch(f, entry, words(cond, variant, imm(n)), yes, no);
    arm(f, yes, 1);
    build::start(f, no);
    done(f, no);
}

/// A test for `rest` between other variants is of two spans of tags, so the select stays.
fn tests(r: &mut Run) {
    asks(&mut r.f, 3, Cond::Eq, 2);
    let f = r.simplified(false);
    assert!(selects(f) == 0 && tests_of(f, FIRST_TAG + 2).0 == 1);
    for (rest, cond, n, left) in [
        (0, Cond::Eq, 0, 0),
        (5, Cond::Ne, 5, 0),
        (1, Cond::Ult, 3, 0),
        (4, Cond::Ult, 3, 0),
        (3, Cond::Eq, 3, 1),
    ] {
        asks(&mut r.f, rest, cond, n);
        assert!(selects(r.simplified(false)) == left);
    }
}

/// A switch with an arm for each key, and one for the other variants.
fn matches(f: &mut Func, rest: u64, keys: &[u64]) {
    let entry = open(f, 1);
    let on = number(f, rest);
    let other = build::label(f);
    for &key in keys {
        let to = build::label(f);
        build::push_case(f, Case { key, to });
    }
    let cases = support::run::from(0, keys.len());
    let otherwise = Otherwise::Goto { to: other };
    let end = Term::Switch {
        on,
        cases,
        otherwise,
    };
    build::end(f, entry, end);
    arm(f, other, 99);
    for k in 0..keys.len() {
        let case = f.cases[k];
        arm(f, case.to, case.key);
    }
}

/// Where `rest` has an arm, the default may take one row and no more.
fn switches(r: &mut Run) {
    matches(&mut r.f, 3, &[0, 1, 4]);
    assert!(selects(r.simplified(false)) == 0);
    matches(&mut r.f, 3, &[0, 1, 2, 3, 5]);
    assert!(selects(r.simplified(false)) == 0);
    matches(&mut r.f, 3, &[0, 3, 5]);
    assert!(selects(r.simplified(false)) == 1);
}

pub fn cases(r: &mut Run) {
    tests(r);
    switches(r);
}
