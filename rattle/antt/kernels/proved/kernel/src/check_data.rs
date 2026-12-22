// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules of records, point constructors and the two formal coercions.
use crate::prelude::*;
use crate::scope::*;
use crate::{check_cube, data, decl, kan, level};

fn same_labels(a: T, b: T) -> bool {
    let mut i = 0;
    while i < len(a) && aux(kid(a, i)) == aux(kid(b, i)) {
        i += 1;
    }
    i == len(a)
}

fn record_form(m: &mut M, g: &G, cx: T, ty: T) -> T {
    let form = knot::whnf(m, g, cx, ty);
    data::record_type(m, g, cx, form)
}

pub fn check_rec(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let rt = record_form(m, g, cx, ty);
    want(tag(rt) == RECTY, EXPECTED_RECORD);
    want(len(kid(t, 0)) == len(kid(rt, 0)), FIELD_MISMATCH);
    assert!(len(t) == 1 + len(kid(t, 0)));
    want(same_labels(kid(t, 0), kid(rt, 0)), FIELD_MISMATCH);
    entries(m, g, cx, s, t, 1, kid(rt, 1));
}

pub fn check_tuple(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let rt = headed(m, g, cx, ty, TUPLETY, EXPECTED_RECORD);
    want(aux(rt) == len(t) as u64, INDEX_MISMATCH);
    entries(m, g, cx, s, t, 0, kid(rt, 0));
}

pub fn check_con(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let form = knot::whnf(m, g, cx, ty);
    let tele = data::con_type(m, g, form, aux(t));
    want(!is_none(tele), EXPECTED_DATA_TYPE);
    want(len(t) == data::con_fields(m, g, aux(t)), CONSTRUCTOR_ARITY);
    let target = entries(m, g, cx, s, t, 0, tele);
    same_type(m, g, cx, target, form, INDEX_MISMATCH)
}

/// The line at a dimension is a sort that has indices, at all its arguments: the DATA, and the tuple of its parameters.
fn sort_at(m: &mut M, g: &G, cx: T, line: T, r: T) -> (T, T) {
    let ty = app(m, line, r);
    let form = knot::whnf(m, g, cx, ty);
    want(
        tag(form) == APP && tag(kid(form, 0)) == DATA,
        EXPECTED_DATA_TYPE,
    );
    let x = kid(form, 0);
    let d = indexed(m, g, x);
    want(
        len(form) == 1 + decl::np(d) + decl::ni(d, (aux(x) % PAIR) as usize),
        EXPECTED_DATA_TYPE,
    );
    let mut ps = buffer(m);
    push_kids(&mut ps, form, 1, 1 + decl::np(d));
    (x, finish(m, TUPLE, 0, ps))
}

/// The declaration of a DATA or TCOE, whose sort has indices.
fn indexed(m: &mut M, g: &G, x: T) -> T {
    let d = data::declaration_of(m, g, x);
    want(
        !data::is_open(g, aux(x) / PAIR) && decl::ni(d, (aux(x) % PAIR) as usize) != 0,
        EXPECTED_DATA_TYPE,
    );
    d
}

/// The parameters do not move along the line.
fn line_of_indices(m: &mut M, g: &G, cx: T, line: T) {
    let (dim, zero) = (mk0(m, DIMT, 0), mk0(m, I0, 0));
    let (y, q) = sort_at(m, g, cx, line, zero);
    let z = fvar(m, above(above(top(cx), line), q), dim);
    let (x, p) = sort_at(m, g, cx, line, z);
    want(
        aux(x) == aux(y) && level::equal(kid(x, 0), kid(y, 0)),
        EXPECTED_DATA_TYPE,
    );
    let d = indexed(m, g, x);
    let ty = at_levels(m, kid(x, 0), decl::param_type(d));
    want(knot::conv(m, g, cx, ty, p, q), TYPE_MISMATCH)
}

fn infer_lcoe(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = check_cube::infer_coe(m, g, cx, s, t);
    let line = val(m, s, t, 2);
    line_of_indices(m, g, cx, line);
    ty
}

fn infer_tcoe(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let v = layer(m, &s.terms, t);
    assert!(tag(v) == TCOE);
    let d = indexed(m, g, v);
    let r = checked_as(m, g, cx, s, kid(t, 1), DIMT);
    checked_as(m, g, cx, s, kid(t, 2), DIMT);
    let (dim, params) = (
        mk0(m, DIMT, 0),
        at_levels(m, kid(v, 0), decl::param_type(d)),
    );
    let lines = mk2(m, PI, 0, dim, params);
    let line = checked(m, g, cx, s, kid(t, 3), lines);
    let p = app(m, line, r);
    let indices = data::at_one(
        m,
        kid(v, 0),
        decl::index_type(d, (aux(v) % PAIR) as usize),
        p,
    );
    let delta = checked(m, g, cx, s, kid(t, 4), indices);
    let start = mk3(m, DATA1, aux(v), kid(v, 0), p, delta);
    knot::check(m, g, cx, s, kid(t, 5), start);
    kan::type_of(m, g, v)
}

pub fn infer_data(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    match tag(t) {
        LCOE => infer_lcoe(m, g, cx, s, t),
        TCOE => infer_tcoe(m, g, cx, s, t),
        PCON1 => crate::check_open::infer_path(m, g, cx, s, t),
        FHCOM => crate::check_open::infer_fhcom(m, g, cx, s, t),
        FCOE => crate::check_open::infer_fcoe(m, g, cx, s, t),
        _ => no!(CANNOT_INFER),
    }
}
