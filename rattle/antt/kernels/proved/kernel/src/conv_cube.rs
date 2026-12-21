// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Congruence and η at the formers of the cube. The two sides of a congruence have one tag.
use crate::conv_base::*;
use crate::prelude::*;
use crate::{cof, data, decl, kan, level};

/// Kids `k` and `k + 1`.
fn ends(cx: T, a: T, b: T, k: usize) -> bool {
    cof::same_dim(cx, kid(a, k), kid(b, k)) && cof::same_dim(cx, kid(a, k + 1), kid(b, k + 1))
}

/// The first four kids of two VTY or VPROJ.
pub fn v_types(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    if !cof::same_dim(cx, kid(a, 0), kid(b, 0)) || !knot::eq(m, g, cx, none(), kid(a, 2), kid(b, 2))
    {
        return false;
    }
    let zero = mk0(m, I0, 0);
    let face = mk2(m, CEQ, 0, kid(a, 0), zero);
    if !under(m, g, cx, face, none(), kid(a, 1), kid(b, 1)) {
        return false;
    }
    let equiv = kan::equiv_type(m, g, kid(a, 1), kid(a, 2));
    under(m, g, cx, face, given(equiv), kid(a, 3), kid(b, 3))
}

/// [r, s, A, φ, line] of two FCOM or CAP (`ty` is none), or of two HCOM or FHCOM (`ty` is A).
pub fn tubes(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    ends(cx, a, b, 0)
        && cof::equivalent(m, cx, kid(a, 3), kid(b, 3))
        && knot::eq(m, g, cx, none(), kid(a, 2), kid(b, 2))
        && lines(m, g, cx, kid(a, 3), ty, kid(a, 4), kid(b, 4))
}

/// HCOM or FHCOM.
pub fn composites(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    let ty = given(kid(a, 2));
    tubes(m, g, cx, ty, a, b) && knot::eq(m, g, cx, ty, kid(a, 5), kid(b, 5))
}

pub fn coercions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    let always = mk0(m, TOP, 0);
    if !ends(cx, a, b, 0) || !lines(m, g, cx, always, none(), kid(a, 2), kid(b, 2)) {
        return false;
    }
    let start = app(m, kid(a, 2), kid(a, 0));
    knot::eq(m, g, cx, given(start), kid(a, 3), kid(b, 3))
}

fn param_type(m: &mut M, g: &G, v: T) -> T {
    let d = data::declaration_of(m, g, v);
    given(at_levels(m, kid(v, 0), decl::param_type(d)))
}

fn index_type(m: &mut M, g: &G, v: T, p: T) -> T {
    let d = data::declaration_of(m, g, v);
    given(data::at_one(
        m,
        kid(v, 0),
        decl::index_type(d, (aux(v) % PAIR) as usize),
        p,
    ))
}

/// Two LEVELED nodes of one tag name one instance of one item.
#[inline(always)]
pub fn one_instance(a: T, b: T) -> bool {
    aux(a) == aux(b) && level::equal(kid(a, 0), kid(b, 0))
}

/// FCOE: [levels, p, r, s, D, t]
pub fn formal_coercions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    if !one_instance(a, b) || !ends(cx, a, b, 2) {
        return false;
    }
    let params = param_type(m, g, a);
    let indices = index_type(m, g, a, kid(a, 1));
    let always = mk0(m, TOP, 0);
    let at = app(m, kid(a, 4), kid(a, 2));
    let start = mk3(m, DATA1, aux(a), kid(a, 0), kid(a, 1), at);
    knot::eq(m, g, cx, params, kid(a, 1), kid(b, 1))
        && lines(m, g, cx, always, indices, kid(a, 4), kid(b, 4))
        && knot::eq(m, g, cx, start, kid(a, 5), kid(b, 5))
}

/// TCOE: [levels, r, s, P, δ, t]
pub fn total_coercions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    if !one_instance(a, b) || !ends(cx, a, b, 1) {
        return false;
    }
    let params = param_type(m, g, a);
    let p = app(m, kid(a, 3), kid(a, 1));
    let indices = index_type(m, g, a, p);
    let always = mk0(m, TOP, 0);
    let start = mk3(m, DATA1, aux(a), kid(a, 0), p, kid(a, 4));
    lines(m, g, cx, always, params, kid(a, 3), kid(b, 3))
        && knot::eq(m, g, cx, indices, kid(a, 4), kid(b, 4))
        && knot::eq(m, g, cx, start, kid(a, 5), kid(b, 5))
}

/// Two neutrals of the cube.
pub fn neutrals(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    match tag(a) {
        COE => coercions(m, g, cx, a, b),
        HCOM => composites(m, g, cx, a, b),
        TCOE => total_coercions(m, g, cx, a, b),
        VPROJ => knot::spines(m, g, cx, kid(a, 4), kid(b, 4)) && v_types(m, g, cx, a, b),
        CAP => knot::spines(m, g, cx, kid(a, 5), kid(b, 5)) && tubes(m, g, cx, none(), a, b),
        _ => false,
    }
}

/// Two head forms of the cube.
pub fn heads(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    match tag(a) {
        VTY => v_types(m, g, cx, a, b),
        FCOM => tubes(m, g, cx, none(), a, b),
        FHCOM => composites(m, g, cx, a, b),
        FCOE => formal_coercions(m, g, cx, a, b),
        DATA1 => crate::open_data::same_sort(m, g, cx, a, b),
        PCON1 => crate::open_data::same_path(m, g, cx, a, b),
        _ => false,
    }
}

/// The least type of `v` is `ty`. (A V type or a composite may come to a universe, and the rules are cumulative.)
fn has_type(m: &mut M, g: &G, cx: T, ty: T, v: T) -> bool {
    let own = match tag(v) {
        VIN => mk4(m, VTY, 0, kid(v, 0), kid(v, 1), kid(v, 2), kid(v, 3)),
        BOX => mk5(
            m,
            FCOM,
            0,
            kid(v, 0),
            kid(v, 1),
            kid(v, 2),
            kid(v, 3),
            kid(v, 4),
        ),
        _ => knot::type_of(m, g, cx, v),
    };
    !is_none(own) && knot::eq(m, g, cx, none(), own, ty)
}

/// η at a VTY or an FCOM.
pub fn eta(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    if !has_type(m, g, cx, ty, a) || !has_type(m, g, cx, ty, b) {
        false
    } else if tag(ty) == VTY {
        eta_v(m, g, cx, ty, a, b)
    } else {
        tag(ty) == FCOM && eta_composite(m, g, cx, ty, a, b)
    }
}

fn eta_v(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    let x = mk5(
        m,
        VPROJ,
        0,
        kid(ty, 0),
        kid(ty, 1),
        kid(ty, 2),
        kid(ty, 3),
        a,
    );
    let y = mk5(
        m,
        VPROJ,
        0,
        kid(ty, 0),
        kid(ty, 1),
        kid(ty, 2),
        kid(ty, 3),
        b,
    );
    let zero = mk0(m, I0, 0);
    let face = mk2(m, CEQ, 0, kid(ty, 0), zero);
    knot::eq(m, g, cx, given(kid(ty, 2)), x, y) && under(m, g, cx, face, ty, a, b)
}

fn eta_composite(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    let x = mk6(
        m,
        CAP,
        0,
        kid(ty, 0),
        kid(ty, 1),
        kid(ty, 2),
        kid(ty, 3),
        kid(ty, 4),
        a,
    );
    let y = mk6(
        m,
        CAP,
        0,
        kid(ty, 0),
        kid(ty, 1),
        kid(ty, 2),
        kid(ty, 3),
        kid(ty, 4),
        b,
    );
    knot::eq(m, g, cx, given(kid(ty, 2)), x, y) && under(m, g, cx, kid(ty, 3), ty, a, b)
}
