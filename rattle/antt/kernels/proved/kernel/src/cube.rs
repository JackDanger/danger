// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules that read ends, faces and boundaries.
use crate::cof::{clauses, end_of, equivalent, holds, same_dim};
use crate::prelude::*;
use crate::{data, decl, kan};

#[inline(always)]
fn ends_meet(cx: T, v: T, at: usize) -> bool {
    same_dim(cx, kid(v, at), kid(v, at + 1))
}

/// Kid `then`, if the ends from `at` on meet.
#[inline(always)]
fn at_rest(cx: T, v: T, at: usize, then: usize) -> T {
    if ends_meet(cx, v, at) {
        kid(v, then)
    } else {
        none()
    }
}

fn component(m: &mut M, cx: T, v: T) -> T {
    if holds(m, cx, kid(v, 0)) {
        kid(v, 1)
    } else if holds(m, cx, kid(v, 2)) {
        kid(v, 3)
    } else {
        none()
    }
}

/// Of an HCOM, FHCOM or FCOM.
fn cap_or_tube(m: &mut M, cx: T, v: T, cap: usize) -> T {
    if ends_meet(cx, v, 0) {
        kid(v, cap)
    } else if holds(m, cx, kid(v, 3)) {
        app(m, kid(v, 4), kid(v, 1))
    } else {
        none()
    }
}

/// Of a VTY or VIN.
fn at_end(cx: T, v: T, at: usize) -> T {
    match end_of(cx, kid(v, 0)) {
        I0 => kid(v, at),
        I1 => kid(v, at + 1),
        _ => none(),
    }
}

fn vproj_at_end(m: &mut M, cx: T, v: T) -> T {
    match end_of(cx, kid(v, 0)) {
        I0 => {
            let f = mk1(m, PROJ, 0, kid(v, 3));
            app(m, f, kid(v, 4))
        }
        I1 => kid(v, 4),
        _ => none(),
    }
}

fn box_on_face(m: &mut M, cx: T, v: T) -> T {
    if ends_meet(cx, v, 0) {
        kid(v, 6)
    } else if holds(m, cx, kid(v, 3)) {
        kid(v, 5)
    } else {
        none()
    }
}

fn cap_on_face(m: &mut M, cx: T, v: T) -> T {
    if ends_meet(cx, v, 0) {
        kid(v, 5)
    } else if holds(m, cx, kid(v, 3)) {
        mk4(m, COE, 0, kid(v, 1), kid(v, 0), kid(v, 4), kid(v, 5))
    } else {
        none()
    }
}

fn path_on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
    let head = kid(v, 0);
    if tag(head) != PATHCON || data::is_open(g, aux(head) / PAIR) {
        return none();
    }
    let d = data::declaration_of(m, g, head);
    let c = decl::con(d, (aux(head) % PAIR) as usize);
    let from = 1 + decl::np(d) + decl::nf(c);
    if len(v) != from + decl::dims(c) || decl::dims(c) == 0 {
        return none();
    }
    let phi = data::at_kids(m, kid(head, 0), decl::face(c), v, from, len(v));
    if holds(m, cx, phi) {
        data::at_kids(m, kid(head, 0), decl::boundary(c), v, 1, len(v))
    } else {
        none()
    }
}

/// One step of a SPLIT, COE, HCOM, VTY, VIN, VPROJ, FCOM, BOX, CAP, FHCOM, LCOE, FCOE, TCOE or applied PATHCON whose ends meet or
/// whose face holds; else none.
pub fn on_face(m: &mut M, g: &G, cx: T, v: T) -> T {
    match tag(v) {
        SPLIT => component(m, cx, v),
        COE | LCOE => at_rest(cx, v, 0, 3),
        FCOE => at_rest(cx, v, 2, 5),
        TCOE => at_rest(cx, v, 1, 5),
        HCOM | FHCOM => cap_or_tube(m, cx, v, 5),
        FCOM => cap_or_tube(m, cx, v, 2),
        VTY => at_end(cx, v, 1),
        VIN => at_end(cx, v, 4),
        VPROJ => vproj_at_end(m, cx, v),
        BOX => box_on_face(m, cx, v),
        CAP => cap_on_face(m, cx, v),
        APP => path_on_face(m, g, cx, v),
        PCON1 => crate::open_data::on_face(m, g, cx, v),
        _ => none(),
    }
}

/// The head form of the type of a neutral; none of anything else.
fn head_type(m: &mut M, g: &G, cx: T, v: T) -> T {
    let ty = knot::type_of(m, g, cx, v);
    if is_none(ty) {
        ty
    } else {
        knot::whnf(m, g, cx, ty)
    }
}

fn ext_app(m: &mut M, g: &G, cx: T, e: T, r: T) -> T {
    if former(e) == ELAM {
        return inst(m, e, 0, r);
    }
    let ty = head_type(m, g, cx, e);
    if former(ty) != EXT {
        return none();
    }
    let phi = inst(m, ty, 1, r);
    if holds(m, cx, phi) {
        inst(m, ty, 2, r)
    } else {
        none()
    }
}

fn out_s(m: &mut M, g: &G, cx: T, t: T) -> T {
    if tag(t) == INS {
        return kid(t, 0);
    }
    let ty = head_type(m, g, cx, t);
    if tag(ty) == SUB && holds(m, cx, kid(ty, 1)) {
        kid(ty, 2)
    } else {
        none()
    }
}

#[inline(always)]
fn same_type(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    same(a, b) || knot::conv_ty(m, g, cx, a, b)
}

/// The domains and equivalences that two nodes carry, in each of a LIST of contexts.
fn same_equivs(m: &mut M, g: &G, all: T, x: T, y: T) -> bool {
    let ty = kan::equiv_type(m, g, kid(x, 1), kid(x, 2));
    let mut k = 0;
    while k < len(all) {
        if !same_type(m, g, kid(all, k), kid(x, 1), kid(y, 1))
            || !knot::conv(m, g, kid(all, k), ty, kid(x, 3), kid(y, 3))
        {
            return false;
        }
        k += 1;
    }
    true
}

/// Two nodes carry equal r, A, B and e. V is not injective in the model, so typing does not say so.
fn same_v(m: &mut M, g: &G, cx: T, x: T, y: T) -> bool {
    if !same_dim(cx, kid(x, 0), kid(y, 0)) || !same_type(m, g, cx, kid(x, 2), kid(y, 2)) {
        return false;
    }
    if same(kid(x, 1), kid(y, 1)) && same(kid(x, 3), kid(y, 3)) {
        return true;
    }
    let zero = mk0(m, I0, 0);
    let face = mk2(m, CEQ, 0, kid(x, 0), zero);
    let all = clauses(m, cx, face);
    same_equivs(m, g, all, x, y)
}

/// Two lines of types.
fn same_line(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    let sort = mk0(m, DIMT, 0);
    let z = fvar(m, above(above(top(cx), a), b), sort);
    let a = app(m, a, z);
    let b = app(m, b, z);
    knot::conv_ty(m, g, cx, a, b)
}

fn same_tube(m: &mut M, g: &G, cx: T, phi: T, a: T, b: T) -> bool {
    if same(a, b) {
        return true;
    }
    let all = clauses(m, cx, phi);
    let mut k = 0;
    while k < len(all) {
        if !same_line(m, g, kid(all, k), a, b) {
            return false;
        }
        k += 1;
    }
    true
}

/// Two nodes carry equal r, s, A, φ and B.
fn same_composite(m: &mut M, g: &G, cx: T, x: T, y: T) -> bool {
    same_dim(cx, kid(x, 0), kid(y, 0))
        && same_dim(cx, kid(x, 1), kid(y, 1))
        && same_type(m, g, cx, kid(x, 2), kid(y, 2))
        && equivalent(m, cx, kid(x, 3), kid(y, 3))
        && same_tube(m, g, cx, kid(x, 3), kid(x, 4), kid(y, 4))
}

fn vproj(m: &mut M, g: &G, cx: T, v: T) -> T {
    if tag(kid(v, 4)) == VIN && same_v(m, g, cx, v, kid(v, 4)) {
        kid(kid(v, 4), 5)
    } else {
        none()
    }
}

fn cap(m: &mut M, g: &G, cx: T, v: T) -> T {
    if tag(kid(v, 5)) == BOX && same_composite(m, g, cx, v, kid(v, 5)) {
        kid(kid(v, 5), 6)
    } else {
        none()
    }
}

/// One step of an EAPP, OUTS, VPROJ or CAP with its principal as it stands (exposed): β, or the boundary of its type; else none.
pub fn eliminate(m: &mut M, g: &G, cx: T, v: T) -> T {
    match tag(v) {
        EAPP => ext_app(m, g, cx, kid(v, 0), kid(v, 1)),
        OUTS => out_s(m, g, cx, kid(v, 0)),
        VPROJ => vproj(m, g, cx, v),
        CAP => cap(m, g, cx, v),
        _ => none(),
    }
}
