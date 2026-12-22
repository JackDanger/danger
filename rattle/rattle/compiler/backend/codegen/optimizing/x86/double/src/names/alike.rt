// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether two names, or two rows, are written alike.

ghost { from Rattle.x64_double.specs.Terms use SameNames, SameTerms };

use crate::names::same;
use x64_halves::{Name, Term};
use x64_support::{same_mem, same_whole};

pub fn same_name(a: Name, b: Name) -> bool
    ensures { SameNames result a b }
{
    match a {
        Name::Unknown => false,
        Name::Zero => match b {
            Name::Zero => true,
            _ => false,
        },
        Name::Repeat { bits } => match b {
            Name::Repeat { bits: other } => bits == other,
            _ => false,
        },
        Name::Entry { reg, high } => match b {
            Name::Entry { reg: r, high: h } => reg == r && high == h,
            _ => false,
        },
        Name::Made { nth, high } => match b {
            Name::Made { nth: n, high: h } => nth == n && high == h,
            _ => false,
        },
    }
}

pub fn same_term(x: Term, y: Term) -> bool
    ensures { SameTerms result x y }
{
    match x {
        Term::Given => false,
        Term::Whole { by, a, b } => match y {
            Term::Whole {
                by: by2,
                a: a2,
                b: b2,
            } => same_whole(by, by2) && same(a, a2) && same(b, b2),
            _ => false,
        },
        Term::Fused { f, a, b, c } => match y {
            Term::Fused {
                f: f2,
                a: a2,
                b: b2,
                c: c2,
            } => f == f2 && same(a, a2) && same(b, b2) && same(c, c2),
            _ => false,
        },
        Term::Zip { w, a, b } => match y {
            Term::Zip {
                w: w2,
                a: a2,
                b: b2,
            } => w == w2 && same_name(a, a2) && same_name(b, b2),
            _ => false,
        },
        Term::Extend { by, a } => match y {
            Term::Extend { by: by2, a: a2 } => same_whole(by, by2) && same_name(a, a2),
            _ => false,
        },
        Term::Pack { op, a } => match y {
            Term::Pack { op: op2, a: a2 } => op == op2 && same(a, a2),
            _ => false,
        },
        Term::Shift { op, w, count, a } => match y {
            Term::Shift {
                op: op2,
                w: w2,
                count: count2,
                a: a2,
            } => op == op2 && w == w2 && count == count2 && same(a, a2),
            _ => false,
        },
        Term::Shuffle { order, a } => match y {
            Term::Shuffle {
                order: order2,
                a: a2,
            } => order == order2 && same(a, a2),
            _ => false,
        },
        Term::Loaded { at } => match y {
            Term::Loaded { at: at2 } => same_mem(at, at2),
            _ => false,
        },
        Term::Broadcast { w, at } => match y {
            Term::Broadcast { w: w2, at: at2 } => w == w2 && same_mem(at, at2),
            _ => false,
        },
        Term::Held { reg, bits } => match y {
            Term::Held {
                reg: reg2,
                bits: bits2,
            } => reg.n == reg2.n && bits == bits2,
            _ => false,
        },
    }
}
