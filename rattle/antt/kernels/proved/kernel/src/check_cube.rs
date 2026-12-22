// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules of systems, subtypes, extension types, Kan operations, V and composites.
use crate::prelude::*;
use crate::scope::*;
use crate::{cof, kan};

/// The two sides of a SPLIT have the type under their faces, and agree where both hold.
pub fn sides(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let phi = on_face(m, g, cx, s, kid(t, 0), kid(t, 1), ty);
    let psi = on_face(m, g, cx, s, kid(t, 2), kid(t, 3), ty);
    let both = mk2(m, CAND, 0, phi, psi);
    let (a, b) = (val(m, s, t, 1), val(m, s, t, 3));
    agree_under(m, g, cx, both, ty, a, b)
}

fn is_system_on(face: T, t: T) -> bool {
    tag(t) == SPLIT
        && tag(face) == COR
        && same(kid(face, 0), kid(t, 0))
        && same(kid(face, 1), kid(t, 2))
}

/// `face` is a cofibration, whose value is the answer, and `t` has the type under it. Each row of a system is checked once.
pub fn on_face(m: &mut M, g: &G, cx: T, s: &mut Scope, face: T, t: T, ty: T) -> T {
    if is_system_on(face, t) {
        knot::sides(m, g, cx, s, t, ty);
        return later(m, &s.terms, face);
    }
    let phi = checked_as(m, g, cx, s, face, COFT);
    check_under(m, g, cx, s, phi, t, ty);
    phi
}

fn check_split(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let (phi, psi) = (val(m, s, t, 0), val(m, s, t, 2));
    let either = mk2(m, COR, 0, phi, psi);
    want(cof::holds(m, cx, either), COFIBRATION_NOT_ENTAILED);
    sides(m, g, cx, s, t, ty)
}

/// The value, as it stands, is not 𝕀, 𝔽 or [φ].
fn no_binder_sort(v: T) -> bool {
    let k = former(v);
    if k == DIMT
        || k == COFT
        || k == PRF
        || k == BVAR
        || k == CLO
        || k == WCLO
        || k == THE
        || k == LET
    {
        return false;
    }
    k != APP && k != CASES || len(text(v)) > 1
}

pub fn check_system(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let form = knot::opened(m, g, cx, ty);
    want(no_binder_sort(form), TYPE_MISMATCH);
    check_split(m, g, cx, s, t, form)
}

/// A row whose face holds, if there is one.
fn live_row(m: &mut M, cx: T, s: &Scope, mut t: T) -> T {
    while tag(t) == SPLIT {
        let (phi, psi) = (val(m, s, t, 0), val(m, s, t, 2));
        if cof::holds(m, cx, phi) {
            t = kid(t, 1)
        } else {
            want(cof::holds(m, cx, psi), COFIBRATION_NOT_ENTAILED);
            t = kid(t, 3)
        }
    }
    t
}

pub fn sort_of_split(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let row = live_row(m, cx, s, t);
    let k = knot::sort_of(m, g, cx, s, row);
    check_split(m, g, cx, s, t, k);
    k
}

pub fn sort_of_sub(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let a = checked_as(m, g, cx, s, kid(t, 0), PRE);
    on_face(m, g, cx, s, kid(t, 1), kid(t, 2), a);
    mk0(m, PRE, 0)
}

pub fn check_in_s(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let sub = headed(m, g, cx, ty, SUB, TYPE_MISMATCH);
    let x = checked(m, g, cx, s, kid(t, 0), kid(sub, 0));
    agree_under(m, g, cx, kid(sub, 1), kid(sub, 0), x, kid(sub, 2))
}

pub fn infer_out_s(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    kid(headed(m, g, cx, ty, SUB, TYPE_MISMATCH), 0)
}

/// A dimension of a face, where the bound ones are at these ends.
fn is_one(r: T, ends: &Vec<bool>) -> bool {
    if tag(r) == BVAR {
        want((aux(r) as usize) < ends.len(), EXT_BOUNDARY_SCOPE);
        ends[aux(r) as usize]
    } else if tag(r) == I1 {
        true
    } else {
        want(tag(r) == I0, EXT_BOUNDARY_SCOPE);
        false
    }
}

/// The text is a cofibration on the bound dimensions alone; the answer is whether it holds at these ends.
fn holds_at(m: &mut M, face: T, ends: &Vec<bool>) -> bool {
    advice::stack(&m.adv);
    advice::tick(&mut m.adv, 1);
    if tag(face) == CEQ {
        is_one(kid(face, 0), ends) == is_one(kid(face, 1), ends)
    } else if tag(face) == CAND {
        holds_at(m, kid(face, 0), ends) & holds_at(m, kid(face, 1), ends)
    } else if tag(face) == COR {
        holds_at(m, kid(face, 0), ends) | holds_at(m, kid(face, 1), ends)
    } else if tag(face) == TOP {
        true
    } else {
        want(tag(face) == BOT, EXT_BOUNDARY_SCOPE);
        false
    }
}

/// The EXT of the dimensions that follow.
fn inner_ext(t: T) -> T {
    assert!(
        tag(kid(t, 0)) == EXT
            && aux(kid(t, 0)) + 1 == aux(t)
            && tag(kid(t, 1)) == BOT
            && tag(kid(t, 2)) == ABORT
    );
    kid(t, 0)
}

/// The faces of the extension type are on its own `n` dimensions, and can hold.
fn own_faces(m: &mut M, mut t: T, n: usize) {
    while aux(t) != 0 {
        t = inner_ext(t);
    }
    let ends = advice::check::ends_on(&mut m.adv, kid(t, 1), kid(t, 2), n);
    assert!(ends.len() == n);
    want(
        tag(kid(t, 1)) == BOT || holds_at(m, kid(t, 1), &ends),
        EXT_BOUNDARY_SCOPE,
    )
}

/// The parts of an EXT, under its dimension and those that follow.
fn ext_parts(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    advice::stack(&m.adv);
    let (next, dim) = (s.next, mk0(m, DIMT, 0));
    assume(m, cx, s, dim, dim);
    let k = if aux(t) == 0 {
        let k = kan_type(m, g, cx, s, kid(t, 0), EXPECTED_TYPE);
        let a = val(m, s, t, 0);
        on_face(m, g, cx, s, kid(t, 1), kid(t, 2), a);
        k
    } else {
        ext_parts(m, g, cx, s, inner_ext(t))
    };
    forget(s, next);
    k
}

pub fn infer_ext(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    own_faces(m, t, aux(t) as usize + 1);
    ext_parts(m, g, cx, s, t)
}

pub fn check_elam(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let ext = headed(m, g, cx, ty, EXT, EXPECTED_PATH);
    advice::check::cube_whole(t, text(ext));
    let (next, dim) = (s.next, mk0(m, DIMT, 0));
    let i = assume(m, cx, s, dim, ext);
    let (a, phi, u) = (inst(m, ext, 0, i), inst(m, ext, 1, i), inst(m, ext, 2, i));
    let body = checked(m, g, cx, s, kid(t, 0), a);
    agree_under(m, g, cx, phi, a, body, u);
    forget(s, next)
}

pub fn infer_eapp(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    let ext = headed(m, g, cx, ty, EXT, EXPECTED_PATH);
    want(aux(t) == aux(text(ext)), EXPECTED_PATH);
    let r = checked_as(m, g, cx, s, kid(t, 1), DIMT);
    inst(m, ext, 0, r)
}

/// The text is a line of types; the answer is its value.
fn line_of_types(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    assert!(tag(t) == LAM);
    let (next, dim) = (s.next, mk0(m, DIMT, 0));
    assume(m, cx, s, dim, dim);
    kan_type(m, g, cx, s, kid(t, 0), NOT_KAN);
    forget(s, next);
    later(m, &s.terms, t)
}

/// The premises that COE and LCOE share, and their type.
pub fn infer_coe(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let from = checked_as(m, g, cx, s, kid(t, 0), DIMT);
    let to = checked_as(m, g, cx, s, kid(t, 1), DIMT);
    let line = line_of_types(m, g, cx, s, kid(t, 2));
    let start = app(m, line, from);
    knot::check(m, g, cx, s, kid(t, 3), start);
    app(m, line, to)
}

/// Of [r, s, _, φ, N, …]: the tube N lies in `ty` and meets the value `cap`.
pub fn tube(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T, cap: T) {
    let r = checked_as(m, g, cx, s, kid(t, 0), DIMT);
    checked_as(m, g, cx, s, kid(t, 1), DIMT);
    let dim = mk0(m, DIMT, 0);
    let lines = mk2(m, PI, 0, dim, ty);
    let phi = on_face(m, g, cx, s, kid(t, 3), kid(t, 4), lines);
    let n = val(m, s, t, 4);
    let start = app(m, n, r);
    agree_under(m, g, cx, phi, ty, start, cap)
}

pub fn infer_hcom(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    kan_type(m, g, cx, s, kid(t, 2), NOT_KAN);
    let a = val(m, s, t, 2);
    let cap = checked(m, g, cx, s, kid(t, 5), a);
    tube(m, g, cx, s, t, a, cap);
    a
}

fn at_zero(m: &mut M, r: T) -> T {
    let zero = mk0(m, I0, 0);
    mk2(m, CEQ, 0, r, zero)
}

/// Of [r, A, B, e, …]: they make a V type; the answer is its UNIV.
pub fn infer_v(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let r = checked_as(m, g, cx, s, kid(t, 0), DIMT);
    let k = kan_type(m, g, cx, s, kid(t, 2), EXPECTED_TYPE);
    let phi = at_zero(m, r);
    check_under(m, g, cx, s, phi, kid(t, 1), k);
    let (a, b) = (val(m, s, t, 1), val(m, s, t, 2));
    let equiv = kan::equiv_type(m, g, a, b);
    check_under(m, g, cx, s, phi, kid(t, 3), equiv);
    k
}

/// The same; the answer is the type.
fn v_type(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    infer_v(m, g, cx, s, t);
    let (r, a, b, e) = (
        val(m, s, t, 0),
        val(m, s, t, 1),
        val(m, s, t, 2),
        val(m, s, t, 3),
    );
    mk4(m, VTY, 0, r, a, b, e)
}

pub fn infer_vproj(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let v = v_type(m, g, cx, s, t);
    knot::check(m, g, cx, s, kid(t, 4), v);
    val(m, s, t, 2)
}

fn same_v(m: &mut M, g: &G, cx: T, v: T, ty: T) {
    if !same(v, ty) && !knot::conv_ty(m, g, cx, v, ty) {
        no!(advice::check::other_v(v, knot::whnf(m, g, cx, ty)))
    }
}

pub fn check_vin(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let v = v_type(m, g, cx, s, t);
    same_v(m, g, cx, v, ty);
    let (r, a, b, e) = (
        val(m, s, t, 0),
        val(m, s, t, 1),
        val(m, s, t, 2),
        val(m, s, t, 3),
    );
    let y = checked(m, g, cx, s, kid(t, 5), b);
    let phi = at_zero(m, r);
    check_under(m, g, cx, s, phi, kid(t, 4), a);
    let (f, x) = (mk1(m, PROJ, 0, e), val(m, s, t, 4));
    let image = app(m, f, x);
    agree_under(m, g, cx, phi, b, image, y)
}

/// Of [r, s, A, φ, B, …]: they make a composite type, which is the answer.
fn composite(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let k = kan_type(m, g, cx, s, kid(t, 2), EXPECTED_TYPE);
    advice::check::writable(k);
    let a = val(m, s, t, 2);
    tube(m, g, cx, s, t, k, a);
    let (from, to, phi, b) = (
        val(m, s, t, 0),
        val(m, s, t, 1),
        val(m, s, t, 3),
        val(m, s, t, 4),
    );
    mk5(m, FCOM, 0, from, to, a, phi, b)
}

pub fn infer_cap(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let f = composite(m, g, cx, s, t);
    knot::check(m, g, cx, s, kid(t, 5), f);
    val(m, s, t, 2)
}

pub fn check_box(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    let f = composite(m, g, cx, s, t);
    same_type(m, g, cx, f, ty, ANNOTATION_MISMATCH);
    let (from, to, a, b) = (
        val(m, s, t, 0),
        val(m, s, t, 1),
        val(m, s, t, 2),
        val(m, s, t, 4),
    );
    let cap = checked(m, g, cx, s, kid(t, 6), a);
    let far = app(m, b, to);
    let phi = on_face(m, g, cx, s, kid(t, 3), kid(t, 5), far);
    let side = val(m, s, t, 5);
    let back = mk4(m, COE, 0, to, from, b, side);
    agree_under(m, g, cx, phi, a, back, cap)
}
