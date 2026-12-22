// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules of the formers that only the obligations of an open declaration write.
use crate::open_data::{draft, which};
use crate::prelude::*;
use crate::scope::*;
use crate::{check_cube, data, decl, level};

/// The levels of the text, and the open declaration that it names.
fn named(m: &mut M, g: &G, s: &Scope, t: T) -> (T, T) {
    (level::put_in(m, s.terms.lv, kid(t, 0)), draft(m, g, t))
}

/// Kid 1 of the text is a tuple of parameters.
fn parameters(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, lv: T, d: T) -> T {
    let ty = at_levels(m, lv, decl::param_type(d));
    checked(m, g, cx, s, kid(t, 1), ty)
}

/// Of a DATA1: PRE, or its UNIV once all constructors are there.
pub fn sort_of_data(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let (lv, d) = named(m, g, s, t);
    let p = parameters(m, g, cx, s, t, lv, d);
    let indices = data::at_one(m, lv, decl::index_type(d, which(t)), p);
    knot::check(m, g, cx, s, kid(t, 2), indices);
    if g.stage <= decl::nc(d) as u64 {
        return mk0(m, PRE, 0);
    }
    let k = at_levels(m, lv, kid(d, 1));
    let k = expose(m, k);
    assert!(tag(k) == UNIV && top(k) == 0);
    k
}

/// A chain of `n` CONS, of dimensions.
fn dimensions(m: &mut M, g: &G, cx: T, s: &mut Scope, mut l: T, mut n: usize) {
    while n > 0 {
        assert!(tag(l) == CONS);
        checked_as(m, g, cx, s, kid(l, 0), DIMT);
        l = kid(l, 1);
        n -= 1;
    }
    assert!(tag(l) == NIL)
}

pub fn infer_path(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let (lv, d) = named(m, g, s, t);
    let c = decl::con(d, which(t));
    assert!(aux(t) % PAIR < g.stage && decl::dims(c) != 0 && aux(c) < PAIR);
    let p = parameters(m, g, cx, s, t, lv, d);
    let fields = data::at_one(m, lv, decl::fields_type(c), p);
    let x = checked(m, g, cx, s, kid(t, 2), fields);
    dimensions(m, g, cx, s, kid(t, 3), decl::dims(c));
    let both = mk2(m, LIST, 0, p, x);
    let target = data::at_kids(m, lv, decl::target(c), both, 0, 2);
    mk3(m, DATA1, aux(t) / PAIR * PAIR + aux(c), lv, p, target)
}

pub fn infer_fhcom(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    assert!(tag(kid(t, 2)) == DATA1);
    let a = checked_as(m, g, cx, s, kid(t, 2), PRE);
    let (_, d) = named(m, g, s, kid(t, 2));
    assert!(!decl::is_plain(d));
    let cap = checked(m, g, cx, s, kid(t, 5), a);
    check_cube::tube(m, g, cx, s, t, a, cap);
    a
}

pub fn infer_fcoe(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let (lv, d) = named(m, g, s, t);
    assert!(decl::ni(d, which(t)) != 0);
    let p = parameters(m, g, cx, s, t, lv, d);
    let (from, to) = (
        checked_as(m, g, cx, s, kid(t, 2), DIMT),
        checked_as(m, g, cx, s, kid(t, 3), DIMT),
    );
    let (dim, indices) = (
        mk0(m, DIMT, 0),
        data::at_one(m, lv, decl::index_type(d, which(t)), p),
    );
    let lines = mk2(m, PI, 0, dim, indices);
    let line = checked(m, g, cx, s, kid(t, 4), lines);
    let (first, last) = (app(m, line, from), app(m, line, to));
    let start = mk3(m, DATA1, aux(t), lv, p, first);
    knot::check(m, g, cx, s, kid(t, 5), start);
    mk3(m, DATA1, aux(t), lv, p, last)
}
