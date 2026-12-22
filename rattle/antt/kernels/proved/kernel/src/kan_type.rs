// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The right sides of `coe` and `hcom` at Π, records, extension types, V and composites.
//!
//! `v` is the COE or HCOM, and `ty` its type in head form: of a COE, at the dimension named `z`, which is above all in `v`.
use crate::line::*;
use crate::prelude::*;
use crate::{codes, cof, data, globals};

#[inline(always)]
fn rule_text(g: &G, rule: usize) -> T {
    kid(globals::find(g, COE, 0), rule)
}

/// A text of codes.rs at its arguments.
pub fn rule(m: &mut M, g: &G, rule: usize, args: &[T]) -> T {
    let t = rule_text(g, rule);
    let e = Env {
        vals: tail(m, args, 0),
        base: none(),
        lv: none(),
    };
    let v = later(m, &e, t);
    leave(m, e);
    v
}

/// The codomain of a Π, as a function.
fn family(m: &mut M, pi: T) -> T {
    let e = enter(m, pi);
    let t = mk1(m, LAM, 0, kid(text(pi), 1));
    let f = later(m, &e, t);
    leave(m, e);
    f
}

pub fn coe_pi(m: &mut M, g: &G, v: T, z: u64, ty: T) -> T {
    let (a, b) = (part(m, ty, 0), family(m, ty));
    let args = [
        kid(v, 0),
        kid(v, 1),
        line(m, z, a),
        line(m, z, b),
        kid(v, 3),
    ];
    rule(m, g, codes::COE_PI, &args)
}

pub fn hcom_pi(m: &mut M, g: &G, v: T, ty: T) -> T {
    let args = [
        kid(v, 0),
        kid(v, 1),
        family(m, ty),
        kid(v, 3),
        kid(v, 4),
        kid(v, 5),
    ];
    rule(m, g, codes::HCOM_PI, &args)
}

// Records.

/// The field `label` of `v`, along the line `l` as far as `s`.
fn field(m: &mut M, g: &G, v: T, by_com: bool, label: u64, l: T, s: T) -> T {
    if tag(v) == COE {
        let t = mk1(m, PROJ, label, kid(v, 3));
        return mk4(m, COE, 0, kid(v, 0), s, l, t);
    }
    let j = bvar(m, 0);
    let tube = applied(m, kid(v, 4), j);
    let tube = mk1(m, PROJ, label, tube);
    let (tube, cap) = (dim_lam(m, tube), mk1(m, PROJ, label, kid(v, 5)));
    if by_com {
        let args = [kid(v, 0), s, l, kid(v, 3), tube, cap];
        rule(m, g, codes::COM, &args)
    } else {
        let a = applied(m, l, s);
        mk6(m, HCOM, 0, kid(v, 0), s, a, kid(v, 3), tube, cap)
    }
}

#[inline(always)]
fn marked(marks: T, k: usize) -> bool {
    k >= len(marks) || aux(kid(marks, k)) != 0
}

fn fields(
    m: &mut M,
    g: &G,
    v: T,
    z: u64,
    ty: T,
    marks: T,
    mut tele: T,
    n: usize,
    mut out: Vec<T>,
) -> Vec<T> {
    let w = dimension(m, z);
    let mut k = 0;
    while k < n {
        advice::tick(&mut m.adv, 1);
        let pi = expose(m, tele);
        assert!(former(pi) == PI);
        let a = part(m, pi, 0);
        let l = line(m, z, a);
        out.push(field(
            m,
            g,
            v,
            marked(marks, k),
            data::label(ty, k),
            l,
            kid(v, 1),
        ));
        let filler = field(m, g, v, marked(marks, k), data::label(ty, k), l, w);
        tele = inst(m, pi, 1, filler);
        k += 1;
    }
    out
}

/// Of a COE or an HCOM, at a RECTY or a TUPLETY. `marks`: a LIST that says which fields are composed by `com`, as are all past it.
pub fn record(m: &mut M, g: &G, v: T, z: u64, ty: T, marks: T) -> T {
    let mut out = buffer(m);
    let it = if tag(ty) == RECTY {
        out.push(kid(ty, 0));
        let out = fields(m, g, v, z, ty, marks, kid(ty, 1), len(kid(ty, 0)), out);
        finish(m, REC, 0, out)
    } else {
        assert!(tag(ty) == TUPLETY);
        let out = fields(m, g, v, z, ty, marks, kid(ty, 0), aux(ty) as usize, out);
        finish(m, TUPLE, 0, out)
    };
    assert!(top(it) <= z);
    it
}

// Extension types.

/// Kid `which` of the innermost of the `k + 1` binders of an extension type, with its dimensions at the indices from `base` on.
fn under_dims(m: &mut M, ty: T, k: usize, which: usize, base: usize) -> T {
    advice::stack(&m.adv);
    assert!(former(ty) == EXT && aux(text(ty)) == k as u64);
    let name = top(ty);
    let i = dimension(m, name);
    let x = inst(m, ty, if k == 0 { which } else { 0 }, i);
    let x = expose(m, x);
    let x = if k == 0 {
        x
    } else {
        under_dims(m, x, k - 1, which, base)
    };
    abstracted(m, name, base + k, x)
}

/// `e` at the `n` indices from `base` on.
fn at_dims(m: &mut M, mut e: T, mut n: usize, base: usize) -> T {
    while n > 0 {
        n -= 1;
        let i = bvar(m, base + n);
        e = mk2(m, EAPP, 0, e, i);
    }
    e
}

fn cube(m: &mut M, mut body: T, mut n: usize) -> T {
    while n > 0 {
        n -= 1;
        body = mk1(m, ELAM, 0, body);
    }
    assert!(closed(body));
    body
}

/// `λ z.` kid `which`, under the dimensions.
fn ext_line(m: &mut M, z: u64, ty: T, k: usize, which: usize) -> T {
    let x = under_dims(m, ty, k, which, 1);
    let x = abstracted(m, z, 0, x);
    dim_lam(m, x)
}

pub fn coe_ext(m: &mut M, g: &G, v: T, z: u64, ty: T) -> T {
    let k = aux(text(ty)) as usize;
    let (l, phi, e) = (
        ext_line(m, z, ty, k, 0),
        under_dims(m, ty, k, 1, 0),
        at_dims(m, kid(v, 3), k + 1, 0),
    );
    if tag(phi) == BOT {
        let body = mk4(m, COE, 0, kid(v, 0), kid(v, 1), l, e);
        return cube(m, body, k + 1);
    }
    assert!(top(phi) <= z && tag(phi) >= TOP && tag(phi) <= COR);
    let args = [kid(v, 0), kid(v, 1), l, phi, ext_line(m, z, ty, k, 2), e];
    let (t, args) = (rule_text(g, codes::COM), tail(m, &args, 0));
    let body = substituted(m, t, none(), args);
    cube(m, body, k + 1)
}

pub fn hcom_ext(m: &mut M, v: T, ty: T) -> T {
    let k = aux(text(ty)) as usize;
    let (a, phi, u) = (
        under_dims(m, ty, k, 0, 0),
        under_dims(m, ty, k, 1, 0),
        under_dims(m, ty, k, 2, 1),
    );
    let j = bvar(m, 0);
    let tube = applied(m, kid(v, 4), j);
    let tube = at_dims(m, tube, k + 1, 1);
    let (u, tube, cap) = (
        dim_lam(m, u),
        dim_lam(m, tube),
        at_dims(m, kid(v, 5), k + 1, 0),
    );
    let (faces, tubes) = (
        mk2(m, COR, 0, phi, kid(v, 3)),
        mk4(m, SPLIT, 0, phi, u, kid(v, 3), tube),
    );
    let body = mk6(m, HCOM, 0, kid(v, 0), kid(v, 1), a, faces, tubes, cap);
    cube(m, body, k + 1)
}

// V types and composites.

/// Whether the dimension is `z`. If not, `z` does not occur in it.
fn is_named(z: u64, r: T) -> bool {
    if tag(r) == FVAR && aux(r) == z {
        return true;
    }
    assert!(top(r) <= z && (tag(r) == FVAR || tag(r) == I0 || tag(r) == I1));
    false
}

pub fn coe_v(m: &mut M, g: &G, v: T, z: u64, ty: T) -> T {
    let (j, b) = (expose(m, kid(ty, 0)), line(m, z, kid(ty, 2)));
    if is_named(z, j) {
        if tag(kid(v, 1)) == I1 {
            let r = kid(v, 0);
            let (a0, b0, e0) = (
                moved(m, z, kid(ty, 1), r),
                moved(m, z, kid(ty, 2), r),
                moved(m, z, kid(ty, 3), r),
            );
            let t = mk5(m, VPROJ, 0, r, a0, b0, e0, kid(v, 3));
            return mk4(m, COE, 0, r, kid(v, 1), b, t);
        }
        let (a, e) = (mk1(m, LAM, 0, kid(ty, 1)), mk1(m, LAM, 0, kid(ty, 3)));
        let args = [
            kid(v, 0),
            kid(v, 1),
            line(m, z, a),
            b,
            line(m, z, e),
            kid(v, 3),
        ];
        rule(m, g, codes::COE_V_ALONG, &args)
    } else {
        let args = [
            kid(v, 0),
            kid(v, 1),
            j,
            line(m, z, kid(ty, 1)),
            b,
            line(m, z, kid(ty, 3)),
            kid(v, 3),
        ];
        rule(m, g, codes::COE_V_ACROSS, &args)
    }
}

pub fn hcom_v(m: &mut M, g: &G, v: T, ty: T) -> T {
    let args = [
        kid(v, 0),
        kid(v, 1),
        kid(ty, 0),
        kid(ty, 1),
        kid(ty, 2),
        kid(ty, 3),
        kid(v, 3),
        kid(v, 4),
        kid(v, 5),
    ];
    rule(m, g, codes::HCOM_V, &args)
}

/// `∀ z. φ`.
fn for_all(m: &mut M, z: u64, phi: T) -> T {
    advice::stack(&m.adv);
    advice::tick(&mut m.adv, 1);
    let phi = expose(m, phi);
    if tag(phi) == CEQ {
        let (r, s) = (expose(m, kid(phi, 0)), expose(m, kid(phi, 1)));
        let (x, y) = (is_named(z, r), is_named(z, s));
        if x && y {
            mk0(m, TOP, 0)
        } else if x || y {
            mk0(m, BOT, 0)
        } else {
            mk2(m, CEQ, 0, r, s)
        }
    } else if tag(phi) == CAND || tag(phi) == COR {
        let (a, b) = (for_all(m, z, kid(phi, 0)), for_all(m, z, kid(phi, 1)));
        mk2(m, tag(phi), 0, a, b)
    } else {
        assert!(top(phi) <= z && (tag(phi) == FVAR || tag(phi) >= TOP && tag(phi) <= HELD));
        phi
    }
}

/// `x` with `r` for `z`.
fn moved(m: &mut M, z: u64, x: T, r: T) -> T {
    if top(x) <= z {
        return x;
    }
    let l = line(m, z, x);
    inst(m, l, 0, r)
}

pub fn coe_fcom(m: &mut M, g: &G, v: T, z: u64, ty: T) -> T {
    let (r, s, p, q, phi, b) = (
        kid(v, 0),
        kid(v, 1),
        kid(ty, 0),
        kid(ty, 1),
        kid(ty, 3),
        kid(ty, 4),
    );
    let (side, x, meet) = (applied(m, b, q), bvar(m, 0), mk2(m, CEQ, 0, p, q));
    let back = mk4(m, COE, 0, q, p, b, x);
    let back = mk1(m, LAM, 0, back);
    #[rustfmt::skip]
    let args = [
        r, s, line(m, z, kid(ty, 2)), line(m, z, side), line(m, z, back), for_all(m, z, phi), for_all(m, z, meet), kid(v, 3),
        moved(m, z, p, r), moved(m, z, q, r), moved(m, z, phi, r), moved(m, z, b, r),
        moved(m, z, p, s), moved(m, z, q, s), moved(m, z, phi, s), moved(m, z, b, s),
        moved(m, z, kid(ty, 2), r), moved(m, z, kid(ty, 2), s),
    ];
    rule(m, g, codes::COE_COMPOSITE, &args)
}

/// `hcom` with no tube, of `coe`, both from `r` to `s`.
fn bare_com(m: &mut M, r: T, s: T, l: T, t: T) -> T {
    let (ty, face, tube, cap) = (
        applied(m, l, s),
        mk0(m, BOT, 0),
        mk0(m, ABORT, 0),
        mk4(m, COE, 0, r, s, l, t),
    );
    mk6(m, HCOM, 0, r, s, ty, face, tube, cap)
}

fn never(m: &mut M, cx: T, phi: T) -> bool {
    len(cof::clauses(m, cx, phi)) == 0
}

/// What `coe_fcom` comes to where the face holds at both ends and nowhere all along, as for a composite of paths; else none.
pub fn coe_composed(m: &mut M, cx: T, v: T, z: u64, ty: T) -> T {
    if advice::cof::has_atoms(marks(v)) {
        return none();
    }
    let (r, s, p, q, phi) = (kid(v, 0), kid(v, 1), kid(ty, 0), kid(ty, 1), kid(ty, 3));
    let (start, end) = (moved(m, z, phi, r), moved(m, z, phi, s));
    if !cof::holds(m, cx, start) || !cof::holds(m, cx, end) {
        return none();
    }
    let (meet, still) = (mk2(m, CEQ, 0, p, q), mk2(m, CEQ, 0, r, s));
    let (always, flat) = (for_all(m, z, phi), for_all(m, z, meet));
    if !never(m, cx, always) || !never(m, cx, flat) || !never(m, cx, still) {
        return none();
    }
    let (p0, q0, b0) = (
        moved(m, z, p, r),
        moved(m, z, q, r),
        moved(m, z, kid(ty, 4), r),
    );
    let (p1, q1, b1) = (
        moved(m, z, p, s),
        moved(m, z, q, s),
        moved(m, z, kid(ty, 4), s),
    );
    let (down, base) = (
        mk4(m, COE, 0, q0, p0, b0, kid(v, 3)),
        line(m, z, kid(ty, 2)),
    );
    let over = bare_com(m, r, s, base, down);
    bare_com(m, p1, q1, b1, over)
}

pub fn hcom_fcom(m: &mut M, g: &G, v: T, ty: T) -> T {
    let args = [
        kid(v, 0),
        kid(v, 1),
        kid(ty, 0),
        kid(ty, 1),
        kid(ty, 2),
        kid(ty, 3),
        kid(ty, 4),
        kid(v, 3),
        kid(v, 4),
        kid(v, 5),
    ];
    rule(m, g, codes::HCOM_FCOM, &args)
}
