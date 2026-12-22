// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An open declaration has no constants, so its sorts and path constructors stay DATA1 and PCON1: their boundary and congruence.
use crate::prelude::*;
use crate::{cof, data, decl, level};

/// The declaration of a DATA1, PCON1 or FCOE, which is the open one.
pub fn draft(m: &mut M, g: &G, v: T) -> T {
    want(data::is_open(g, aux(v) / PAIR), CANNOT_INFER);
    data::declaration_of(m, g, v)
}

#[inline(always)]
pub fn which(v: T) -> usize {
    (aux(v) % PAIR) as usize
}

/// Appends the `n` entries of a TUPLE.
fn push_tuple(m: &mut M, out: &mut Vec<T>, v: T, n: usize) {
    let t = expose(m, v);
    assert!(tag(t) == TUPLE && len(t) == n);
    push_kids(out, t, 0, n)
}

/// The entries of a chain of CONS.
fn entries(m: &mut M, v: T) -> T {
    let mut out = buffer(m);
    let mut l = expose(m, v);
    while tag(l) == CONS {
        out.push(kid(l, 0));
        l = expose(m, kid(l, 1));
    }
    assert!(tag(l) == NIL);
    finish(m, LIST, 0, out)
}

/// The boundary of a PCON1 whose face holds; else none.
pub fn on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
    if !data::is_open(g, aux(v) / PAIR) {
        return none();
    }
    let d = data::declaration_of(m, g, v);
    let (c, rs) = (decl::con(d, which(v)), entries(m, kid(v, 3)));
    assert!(len(rs) == decl::dims(c) && len(rs) != 0);
    let phi = data::at_kids(m, kid(v, 0), decl::face(c), rs, 0, len(rs));
    if !cof::holds(m, cx, phi) {
        return none();
    }
    let mut all = buffer(m);
    push_tuple(m, &mut all, kid(v, 1), decl::np(d));
    push_tuple(m, &mut all, kid(v, 2), decl::nf(c));
    push_kids(&mut all, rs, 0, len(rs));
    let all = finish(m, LIST, 0, all);
    data::at_kids(m, kid(v, 0), decl::boundary(c), all, 0, len(all))
}

fn same_dims(cx: T, a: T, b: T) -> bool {
    let mut i = 0;
    while i < len(a) && cof::same_dim(cx, kid(a, i), kid(b, i)) {
        i += 1;
    }
    i == len(a) && i == len(b)
}

/// The parameters are equal, and so are the next kids, whose type is written under the parameters.
fn same_parts(m: &mut M, g: &G, cx: T, d: T, a: T, b: T, next: T) -> bool {
    let params = at_levels(m, kid(a, 0), decl::param_type(d));
    if !knot::conv(m, g, cx, params, kid(a, 1), kid(b, 1)) {
        return false;
    }
    let ty = data::at_one(m, kid(a, 0), next, kid(a, 1));
    knot::conv(m, g, cx, ty, kid(a, 2), kid(b, 2))
}

/// Two DATA1.
pub fn same_sort(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    if aux(a) != aux(b) || !level::equal(kid(a, 0), kid(b, 0)) {
        return false;
    }
    let d = data::declaration_of(m, g, a);
    same_parts(m, g, cx, d, a, b, decl::index_type(d, which(a)))
}

/// Two PCON1.
pub fn same_path(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    if aux(a) != aux(b) || !level::equal(kid(a, 0), kid(b, 0)) {
        return false;
    }
    let d = data::declaration_of(m, g, a);
    let (rs, ss) = (entries(m, kid(a, 3)), entries(m, kid(b, 3)));
    same_dims(cx, rs, ss)
        && same_parts(m, g, cx, d, a, b, decl::fields_type(decl::con(d, which(a))))
}
