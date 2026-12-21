// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The right sides of the Kan operations at data, and of the eliminator on formal composites, as the proof's rules write them.
//!
//! Nothing here computes. `x` is a node that names the sort and its levels, and `d` the declaration.
use crate::line::*;
use crate::prelude::*;
use crate::{codes, decl, kan_type};

#[inline(always)]
pub fn second(x: T) -> usize {
    (aux(x) % PAIR) as usize
}

/// The node of this tag over the kids of `v` from `from` up to `to`.
#[inline(always)]
pub fn slice(m: &mut M, tag: u8, aux: u64, v: T, from: usize, to: usize) -> T {
    let mut kids = buffer(m);
    push_kids(&mut kids, v, from, to);
    finish(m, tag, aux, kids)
}

/// `f` at the innermost variable.
fn here(m: &mut M, f: T) -> T {
    let z = bvar(m, 0);
    applied(m, f, z)
}

/// `λ z.` a text under the tuple of parameters, along the line `p`.
fn along(m: &mut M, t: T, lv: T, p: T) -> T {
    let p = here(m, p);
    let body = mk3(m, WCLO, 0, t, lv, p);
    dim_lam(m, body)
}

fn move_index(m: &mut M, d: T, x: T, r: T, s: T, p: T, indices: T) -> T {
    let l = along(m, decl::index_type(d, second(x)), kid(x, 0), p);
    mk4(m, COE, 0, r, s, l, indices)
}

#[inline(always)]
fn tcoe(m: &mut M, x: T, r: T, s: T, p: T, indices: T, t: T) -> T {
    mk6(m, TCOE, aux(x), kid(x, 0), r, s, p, indices, t)
}

/// The type of the TCOE `v`.
pub fn land(m: &mut M, d: T, v: T) -> T {
    let (p, indices) = (
        applied(m, kid(v, 3), kid(v, 2)),
        move_index(m, d, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4)),
    );
    mk3(m, DATA1, aux(v), kid(v, 0), p, indices)
}

/// G4, of the COE `v` along the lines `p` of parameters and `f` of indices.
pub fn coe_data(m: &mut M, d: T, x: T, v: T, p: T, f: T) -> T {
    let (r, s) = (kid(v, 0), kid(v, 1));
    let start = applied(m, f, r);
    let t = tcoe(m, x, r, s, p, start, kid(v, 3));
    if decl::ni(d, second(x)) == 0 {
        return t;
    }
    let (z, indices) = (bvar(m, 0), here(m, f));
    let moved = move_index(m, d, x, z, s, p, indices);
    let (end, l) = (applied(m, p, s), dim_lam(m, moved));
    mk6(m, FCOE, aux(x), kid(x, 0), end, r, s, l, t)
}

/// G6, of the TCOE `v` at the FHCOM `h`.
pub fn tcoe_fhcom(m: &mut M, d: T, v: T, h: T) -> T {
    let tube = here(m, kid(h, 4));
    let tube = tcoe(m, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4), tube);
    let cap = tcoe(m, v, kid(v, 1), kid(v, 2), kid(v, 3), kid(v, 4), kid(h, 5));
    let (ty, tube) = (land(m, d, v), dim_lam(m, tube));
    mk6(m, FHCOM, 0, kid(h, 0), kid(h, 1), ty, kid(h, 3), tube, cap)
}

/// G7, of the TCOE `v` at the FCOE `h`.
pub fn tcoe_fcoe(m: &mut M, d: T, v: T, h: T) -> T {
    let (r, s, p) = (kid(v, 1), kid(v, 2), kid(v, 3));
    let (indices, start, end) = (
        here(m, kid(h, 4)),
        applied(m, kid(h, 4), kid(h, 2)),
        applied(m, p, s),
    );
    let moved = move_index(m, d, v, r, s, p, indices);
    let (l, t) = (dim_lam(m, moved), tcoe(m, v, r, s, p, start, kid(h, 5)));
    mk6(m, FCOE, aux(v), kid(v, 0), end, kid(h, 2), kid(h, 3), l, t)
}

/// A constructor under a TCOE: its row, its aux, the TUPLE of its fields, and its dimensions as CONS and NIL.
pub struct Intro {
    pub row: T,
    pub con: u64,
    pub fields: T,
    pub dims: T,
}

fn move_fields(m: &mut M, v: T, c: &Intro, y: T) -> T {
    let l = along(m, decl::fields_type(c.row), kid(v, 0), kid(v, 3));
    mk4(m, COE, 0, kid(v, 1), y, l, c.fields)
}

fn stage(m: &mut M, v: T, c: &Intro, y: T) -> T {
    let fields = move_fields(m, v, c, y);
    if tag(c.dims) == NIL {
        return mk1(m, CON1, c.con, fields);
    }
    let p = applied(m, kid(v, 3), y);
    mk4(m, PCON1, c.con, kid(v, 0), p, fields, c.dims)
}

fn stage_target(m: &mut M, v: T, c: &Intro, y: T) -> T {
    let (fields, p) = (move_fields(m, v, c, y), applied(m, kid(v, 3), y));
    mk4(m, WCLO, 0, decl::target(c.row), kid(v, 0), fields, p)
}

fn con_line(m: &mut M, d: T, v: T, c: &Intro) -> T {
    let z = bvar(m, 0);
    let target = stage_target(m, v, c, z);
    let moved = move_index(m, d, v, z, kid(v, 2), kid(v, 3), target);
    dim_lam(m, moved)
}

/// `t`, formally coerced from `y` back to the start.
fn back(m: &mut M, d: T, v: T, c: &Intro, y: T, t: T) -> T {
    if decl::ni(d, second(v)) == 0 {
        return t;
    }
    let (end, l) = (applied(m, kid(v, 3), kid(v, 2)), con_line(m, d, v, c));
    mk6(m, FCOE, aux(v), kid(v, 0), end, y, kid(v, 1), l, t)
}

/// G8, of the TCOE `v` at a constructor with no face.
pub fn tcoe_con(m: &mut M, d: T, v: T, c: &Intro) -> T {
    let it = stage(m, v, c, kid(v, 2));
    back(m, d, v, c, kid(v, 2), it)
}

/// G8 at one with faces.
pub fn tcoe_faces(m: &mut M, d: T, v: T, c: &Intro, face: T) -> T {
    let (r, s, p, y) = (kid(v, 1), kid(v, 2), kid(v, 3), bvar(m, 0));
    let (target, it, l) = (
        stage_target(m, v, c, y),
        stage(m, v, c, y),
        con_line(m, d, v, c),
    );
    let tube = tcoe(m, v, y, s, p, target, it);
    let (tube, end, indices) = (
        back(m, d, v, c, y, tube),
        applied(m, p, s),
        applied(m, l, r),
    );
    let (ty, tube, cap) = (
        mk3(m, DATA1, aux(v), kid(v, 0), end, indices),
        dim_lam(m, tube),
        tcoe_con(m, d, v, c),
    );
    mk6(m, FHCOM, 0, s, r, ty, face, tube, cap)
}

fn push_entries(m: &mut M, out: &mut Vec<T>, tuple: T, n: usize) {
    let mut k = 0;
    while k < n {
        out.push(mk1(m, PROJ, k as u64, tuple));
        k += 1;
    }
}

/// `λ z.` the motive of the ELIM `x`, of the tuple `e`.
fn motive_line(m: &mut M, d: T, x: T, e: T, indices: T, t: T) -> T {
    let mut kids = buffer(m);
    kids.push(mk1(m, PROJ, (decl::np(d) + second(x)) as u64, e));
    push_entries(m, &mut kids, indices, decl::ni(d, second(x)));
    kids.push(t);
    let body = finish(m, APP, 0, kids);
    dim_lam(m, body)
}

/// E3, at the FHCOM `h`.
pub fn elim_fhcom(m: &mut M, g: &G, d: T, x: T, e: T, indices: T, h: T) -> T {
    let (w, tube) = (bvar(m, 0), here(m, kid(h, 4)));
    let filler = mk6(
        m,
        FHCOM,
        0,
        kid(h, 0),
        w,
        kid(h, 2),
        kid(h, 3),
        kid(h, 4),
        kid(h, 5),
    );
    let tube = mk4(m, ELIM1, aux(x), kid(x, 0), e, indices, tube);
    let cap = mk4(m, ELIM1, aux(x), kid(x, 0), e, indices, kid(h, 5));
    let args = [
        kid(h, 0),
        kid(h, 1),
        motive_line(m, d, x, e, indices, filler),
        kid(h, 3),
        dim_lam(m, tube),
        cap,
    ];
    kan_type::rule(m, g, codes::COM, &args)
}

/// E4, at the FCOE `h`.
pub fn elim_fcoe(m: &mut M, d: T, x: T, e: T, h: T) -> T {
    assert!(tag(kid(x, 0)) == LIST);
    let mut params = buffer(m);
    push_entries(m, &mut params, e, decl::np(d));
    let (lv, p, z) = (
        slice(m, LIST, 0, kid(x, 0), 0, len(kid(x, 0)) - 1),
        finish(m, TUPLE, 0, params),
        bvar(m, 0),
    );
    let filler = mk6(m, FCOE, aux(x), lv, p, kid(h, 2), z, kid(h, 4), kid(h, 5));
    let (indices, start) = (here(m, kid(h, 4)), applied(m, kid(h, 4), kid(h, 2)));
    let (l, t) = (
        motive_line(m, d, x, e, indices, filler),
        mk4(m, ELIM1, aux(x), kid(x, 0), e, start, kid(h, 5)),
    );
    mk4(m, COE, 0, kid(h, 2), kid(h, 3), l, t)
}
