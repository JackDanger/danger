// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is derived from a declaration: the functions of the proof's rules under their own names, on open texts.
//! Lists are LIST nodes; `s` is σ, `ms` and `qs` are the motives and the methods, `xs` and `hs` the fields and their hypotheses.
use crate::open_text::*;
use crate::prelude::*;
use crate::{decl, shape};

/// The declaration, its own levels, and the motives' universe.
#[derive(Clone, Copy)]
pub struct Own {
    pub d: T,
    pub lv: T,
    pub kappa: T,
}

/// What a boundary term is read at.
#[derive(Clone, Copy)]
pub struct Reading {
    pub p: T,
    pub ms: T,
    pub qs: T,
    pub xs: T,
    pub hs: T,
    pub s: T,
}

/// The level parameters from `i` up to `to`.
fn parameters(m: &mut M, mut i: u64, to: u64) -> T {
    let mut out = buffer(m);
    while i < to {
        let p = mk0(m, PARAM, i);
        let offset = mk0(m, NAT, 0);
        out.push(mk2(m, LEVEL, 0, p, offset));
        i += 1;
    }
    finish(m, LIST, 0, out)
}

fn pair(o: Own, k: usize) -> u64 {
    assert!((k as u64) < PAIR);
    aux(o.d) * PAIR + k as u64
}

fn sort_at(m: &mut M, o: Own, k: usize, p: T, indices: T) -> T {
    let delta = tuple(m, indices);
    mk3(m, DATA1, pair(o, k), o.lv, p, delta)
}

fn line(m: &mut M, body: T) -> T {
    mk1(m, LAM, DIMT as u64, body)
}

fn intro(m: &mut M, o: Own, k: usize, p: T, xs: T, rs: T) -> T {
    if len(rs) == 0 {
        return slice(m, CON, pair(o, k), xs, 0, len(xs));
    }
    let x = tuple(m, xs);
    let nil = mk0(m, NIL, 0);
    let dims = chain(m, CONS, rs, nil);
    mk4(m, PCON1, pair(o, k), o.lv, p, x, dims)
}

// Recursive fields.

fn lifted_by(m: &mut M, mut s: T, mut n: usize) -> T {
    while n > 0 {
        s = lifted(m, s);
        n -= 1;
    }
    s
}

fn lams(m: &mut M, mut n: usize, mut body: T) -> T {
    while n > 0 {
        body = mk1(m, LAM, 0, body);
        n -= 1;
    }
    body
}

/// The field's indices, under its domains.
fn field_indices(m: &mut M, o: Own, f: T, s: T) -> T {
    let inner = lifted_by(m, s, len(kid(f, 0)));
    substs(m, o.lv, kid(f, 1), inner)
}

/// `x ȳ`, under the field's domains.
fn field_applied(m: &mut M, f: T, x: T) -> T {
    let x = up(m, x, len(kid(f, 0)));
    let ys = vars(m, len(kid(f, 0)), 0);
    apps(m, x, ys)
}

/// `h ē (x ȳ)`, under the field's domains.
fn over(m: &mut M, o: Own, f: T, h: T, x: T, s: T) -> T {
    let h = up(m, h, len(kid(f, 0)));
    let indices = field_indices(m, o, f, s);
    let h = apps(m, h, indices);
    let x = field_applied(m, f, x);
    app(m, h, x)
}

fn ind_ty(m: &mut M, o: Own, f: T, p: T, s: T) -> T {
    let p = up(m, p, len(kid(f, 0)));
    let indices = field_indices(m, o, f, s);
    let last = sort_at(m, o, aux(f) as usize - 1, p, indices);
    let doms = subst_tele(m, o.lv, kid(f, 0), s);
    chain(m, PI, doms, last)
}

fn hyp_ty(m: &mut M, o: Own, f: T, motive: T, x: T, s: T) -> T {
    let last = over(m, o, f, motive, x, s);
    let doms = subst_tele(m, o.lv, kid(f, 0), s);
    chain(m, PI, doms, last)
}

// All fields.

fn field_tele(m: &mut M, o: Own, fs: T, mut p: T, mut s: T) -> T {
    let mut out = buffer(m);
    let mut j = 0;
    while j < len(fs) {
        let f = kid(fs, j);
        if aux(f) == 0 {
            out.push(knot::subst(m, o.lv, kid(f, 0), s));
            s = lifted(m, s);
        } else {
            out.push(ind_ty(m, o, f, p, s));
            s = after(m, s, 1);
        }
        p = up(m, p, 1);
        j += 1;
    }
    finish(m, LIST, 0, out)
}

fn method_tele(m: &mut M, o: Own, fs: T, mut p: T, mut ms: T, mut s: T) -> T {
    let mut out = buffer(m);
    let mut j = 0;
    while j < len(fs) {
        let f = kid(fs, j);
        if aux(f) == 0 {
            out.push(knot::subst(m, o.lv, kid(f, 0), s));
            s = lifted(m, s);
        } else {
            out.push(ind_ty(m, o, f, p, s));
            p = up(m, p, 1);
            ms = after(m, ms, 1);
            s = after(m, s, 1);
            let motive = image(m, ms, aux(f) as usize - 1);
            let x = var(m, 0);
            out.push(hyp_ty(m, o, f, motive, x, s));
            s = after(m, s, 1);
        }
        p = up(m, p, 1);
        ms = after(m, ms, 1);
        j += 1;
    }
    finish(m, LIST, 0, out)
}

/// `fieldsOf` and `hypsOf`, at `vars n`.
fn fields_and_hyps(m: &mut M, fs: T, mut n: usize) -> (T, T) {
    let mut xs = buffer(m);
    let mut hs = buffer(m);
    let mut j = 0;
    while j < len(fs) {
        n -= 1;
        xs.push(var(m, n));
        if aux(kid(fs, j)) == 0 {
            hs.push(mk0(m, NIL, 0));
        } else {
            n -= 1;
            hs.push(var(m, n));
        }
        j += 1;
    }
    (finish(m, LIST, 0, xs), finish(m, LIST, 0, hs))
}

/// `allEnv`, or else `extEnv`, over the parameters.
fn field_env(m: &mut M, fs: T, ps: T, xs: T, all: bool) -> T {
    assert!(len(xs) == len(fs));
    let mut s = env_of(m, ps);
    let mut j = 0;
    while j < len(fs) {
        if aux(kid(fs, j)) == 0 {
            s = cons(m, kid(xs, j), s);
        } else if all {
            let nil = mk0(m, NIL, 0);
            s = cons(m, nil, s);
        }
        j += 1;
    }
    s
}

/// `λ ȳ. h ē (x ȳ)` for each recursive field, and NIL for the others.
fn hypotheses(m: &mut M, o: Own, h: T, fs: T, xs: T, mut s: T) -> T {
    let mut out = buffer(m);
    let mut j = 0;
    while j < len(fs) {
        let f = kid(fs, j);
        if aux(f) == 0 {
            s = cons(m, kid(xs, j), s);
            out.push(mk0(m, NIL, 0));
        } else {
            let body = over(m, o, f, h, kid(xs, j), s);
            out.push(lams(m, len(kid(f, 0)), body));
        }
        j += 1;
    }
    finish(m, LIST, 0, out)
}

// Boundary terms. Each function gives `toTm` and `dep`. A λ that is applied has its type written, which denotes nothing.

fn below(m: &mut M, w: Reading) -> Reading {
    let p = up(m, w.p, 1);
    Reading {
        p,
        ms: after(m, w.ms, 1),
        qs: after(m, w.qs, 1),
        xs: after(m, w.xs, 1),
        hs: after(m, w.hs, 1),
        s: lifted(m, w.s),
    }
}

fn read_arguments(m: &mut M, o: Own, w: Reading, args: T) -> (T, T) {
    let mut xs = buffer(m);
    let mut both = buffer(m);
    let mut j = 0;
    while j < len(args) {
        let (t, dep) = knot::read(m, o, w, kid(args, j));
        xs.push(t);
        both.push(t);
        if aux(kid(args, j)) != 0 {
            both.push(dep);
        }
        j += 1;
    }
    (finish(m, LIST, 0, xs), finish(m, LIST, 0, both))
}

fn read_con(m: &mut M, o: Own, w: Reading, b: T) -> (T, T) {
    let k = aux(kid(b, 0)) as usize;
    let (xs, both) = read_arguments(m, o, w, kid(b, 1));
    let rs = substs(m, o.lv, kid(b, 2), w.s);
    let q = image(m, w.qs, k);
    let q = apps(m, q, both);
    (intro(m, o, k, w.p, xs, rs), eapps(m, q, rs))
}

/// `the ((z : 𝕀) → family) f`, applied.
fn at_dimension(m: &mut M, family: T, f: T, r: T) -> T {
    let dim = mk0(m, DIMT, 0);
    let ty = mk2(m, PI, 0, dim, family);
    let f = mk2(m, THE, 0, ty, f);
    mk2(m, APP, 0, f, r)
}

/// `com` along the line whose body is `family`.
fn com(m: &mut M, o: Own, r: T, s: T, family: T, phi: T, n: T, b: T) -> T {
    let l = line(m, family);
    let landing = at_dimension(m, o.kappa, l, s);
    let (j, s1, n1) = (var(m, 0), up(m, s, 1), up(m, n, 1));
    let one = shift(m, 1);
    let one = lifted(m, one);
    let family1 = knot::subst(m, none(), family, one);
    let l1 = line(m, family1);
    let tube = at_dimension(m, family1, n1, j);
    let tube = mk4(m, COE, 0, j, s1, l1, tube);
    let tube = line(m, tube);
    let cap = mk4(m, COE, 0, r, s, l, b);
    mk6(m, HCOM, 0, r, s, landing, phi, tube, cap)
}

fn read_hcom(m: &mut M, o: Own, w: Reading, b: T) -> (T, T) {
    let k = aux(kid(b, 0)) as usize;
    let indices = substs(m, o.lv, kid(b, 1), w.s);
    let r = knot::subst(m, o.lv, kid(b, 2), w.s);
    let s = knot::subst(m, o.lv, kid(b, 3), w.s);
    let phi = knot::subst(m, o.lv, kid(b, 4), w.s);
    let (n, n_dep) = knot::read(m, o, w, kid(b, 5));
    let (cap, cap_dep) = knot::read(m, o, w, kid(b, 6));
    let ty = sort_at(m, o, k, w.p, indices);
    let motive = image(m, w.ms, k);
    let motive = apps(m, motive, indices);
    let (motive1, r1, z, ty1) = (up(m, motive, 1), up(m, r, 1), var(m, 0), up(m, ty, 1));
    let (phi1, n1, cap1) = (up(m, phi, 1), up(m, n, 1), up(m, cap, 1));
    let filler = mk6(m, FHCOM, 0, r1, z, ty1, phi1, n1, cap1);
    let family = app(m, motive1, filler);
    (
        mk6(m, FHCOM, 0, r, s, ty, phi, n, cap),
        com(m, o, r, s, family, phi, n_dep, cap_dep),
    )
}

fn read_fcoe(m: &mut M, o: Own, w: Reading, b: T) -> (T, T) {
    let k = aux(kid(b, 0)) as usize;
    let inner = lifted(m, w.s);
    let indices = substs(m, o.lv, kid(b, 1), inner);
    let r = knot::subst(m, o.lv, kid(b, 2), w.s);
    let s = knot::subst(m, o.lv, kid(b, 3), w.s);
    let (t, dep) = knot::read(m, o, w, kid(b, 4));
    let f = tuple(m, indices);
    let f = line(m, f);
    let motive = image(m, w.ms, k);
    let (motive1, p1, r1, z, f1, t1) = (
        up(m, motive, 1),
        up(m, w.p, 1),
        up(m, r, 1),
        var(m, 0),
        up(m, f, 1),
        up(m, t, 1),
    );
    let filler = mk6(m, FCOE, pair(o, k), o.lv, p1, r1, z, f1, t1);
    let family = apps(m, motive1, indices);
    let family = app(m, family, filler);
    let l = line(m, family);
    (
        mk6(m, FCOE, pair(o, k), o.lv, w.p, r, s, f, t),
        mk4(m, COE, 0, r, s, l, dep),
    )
}

pub fn read(m: &mut M, o: Own, w: Reading, b: T) -> (T, T) {
    advice::tick(&mut m.adv, 64);
    assert!(closed(o.lv));
    let kind = aux(b);
    if kind == NONE as u64 {
        let t = knot::subst(m, o.lv, kid(b, 0), w.s);
        (t, t)
    } else if kind == BVAR as u64 {
        let j = aux(kid(b, 0)) as usize;
        let (x, h, args) = (
            image(m, w.xs, j),
            image(m, w.hs, j),
            substs(m, o.lv, kid(b, 1), w.s),
        );
        (apps(m, x, args), apps(m, h, args))
    } else if kind == CON as u64 {
        read_con(m, o, w, b)
    } else if kind == LAM as u64 {
        let inner = below(m, w);
        let (t, dep) = knot::read(m, o, inner, kid(b, 1));
        (
            mk1(m, LAM, aux(kid(b, 0)), t),
            mk1(m, LAM, aux(kid(b, 0)), dep),
        )
    } else if kind == HCOM as u64 {
        read_hcom(m, o, w, b)
    } else if kind == FCOE as u64 {
        read_fcoe(m, o, w, b)
    } else if kind == SPLIT as u64 {
        let phi = knot::subst(m, o.lv, kid(b, 0), w.s);
        let psi = knot::subst(m, o.lv, kid(b, 2), w.s);
        let (t, t_dep) = knot::read(m, o, w, kid(b, 1));
        let (u, u_dep) = knot::read(m, o, w, kid(b, 3));
        (
            mk4(m, SPLIT, aux(kid(b, 4)), phi, t, psi, u),
            mk4(m, SPLIT, aux(kid(b, 4)), phi, t_dep, psi, u_dep),
        )
    } else {
        let t = mk0(m, ABORT, 0);
        (t, t)
    }
}

// A constructor `c`, which has the number `k`.

fn con_tele(m: &mut M, o: Own, c: T, ps: T) -> T {
    let (p, s) = (tuple(m, ps), env_of(m, ps));
    field_tele(m, o, kid(c, 0), p, s)
}

fn targets(m: &mut M, o: Own, c: T, ps: T, xs: T) -> T {
    let s = field_env(m, kid(c, 0), ps, xs, false);
    substs(m, o.lv, kid(c, 1), s)
}

fn face_at(m: &mut M, o: Own, c: T, rs: T) -> T {
    let s = env_of(m, rs);
    knot::subst(m, o.lv, decl::face(c), s)
}

fn boundary(m: &mut M, o: Own, c: T, ps: T, xs: T, rs: T, ms: T, qs: T, hs: T) -> (T, T) {
    let s = field_env(m, kid(c, 0), ps, xs, true);
    let w = Reading {
        p: tuple(m, ps),
        ms,
        qs,
        xs: nth(m, xs),
        hs,
        s: conss(m, rs, s),
    };
    knot::read(m, o, w, kid(c, 4))
}

/// `exts (n - 1)`.
fn exts(m: &mut M, n: usize, a: T, phi: T, u: T) -> T {
    let mut t = mk3(m, EXT, 0, a, phi, u);
    let mut k = 1;
    while k < n {
        let (bot, abort) = (mk0(m, BOT, 0), mk0(m, ABORT, 0));
        t = mk3(m, EXT, k as u64, t, bot, abort);
        k += 1;
    }
    t
}

/// The motive at the constructor.
fn con_motive(m: &mut M, o: Own, c: T, k: usize, ps: T, ms: T, xs: T, rs: T) -> T {
    let (motive, indices, p) = (
        image(m, ms, decl::sort(c)),
        targets(m, o, c, ps, xs),
        tuple(m, ps),
    );
    let (motive, t) = (apps(m, motive, indices), intro(m, o, k, p, xs, rs));
    app(m, motive, t)
}

fn method_end(m: &mut M, o: Own, c: T, k: usize, ps: T, ms: T, qs: T, xs: T, hs: T) -> T {
    let n = decl::dims(c);
    let rs = vars(m, n, 0);
    if n == 0 {
        return con_motive(m, o, c, k, ps, ms, xs, rs);
    }
    let (ps, xs, ms, qs, hs) = (
        ups(m, ps, n),
        ups(m, xs, n),
        after(m, ms, n),
        after(m, qs, n),
        nth(m, hs),
    );
    let (a, phi, hs) = (
        con_motive(m, o, c, k, ps, ms, xs, rs),
        face_at(m, o, c, rs),
        after(m, hs, n),
    );
    let (_, u) = boundary(m, o, c, ps, xs, rs, ms, qs, hs);
    exts(m, n, a, phi, u)
}

fn method_ty(m: &mut M, o: Own, c: T, k: usize, ps: T, ms: T, qs: T) -> T {
    let (p, s) = (tuple(m, ps), env_of(m, ps));
    let tele = method_tele(m, o, kid(c, 0), p, ms, s);
    let n = len(tele);
    let (xs, hs) = fields_and_hyps(m, kid(c, 0), n);
    let (ps, ms, qs) = (ups(m, ps, n), after(m, ms, n), after(m, qs, n));
    let last = method_end(m, o, c, k, ps, ms, qs, xs, hs);
    chain(m, PI, tele, last)
}

/// The constructor's type, under the parameters, the fields and `n` more variables.
fn con_result(m: &mut M, o: Own, c: T, n: usize) -> T {
    let (ps, xs) = (
        vars(m, decl::np(o.d), decl::nf(c) + n),
        vars(m, decl::nf(c), n),
    );
    let (p, indices) = (tuple(m, ps), targets(m, o, c, ps, xs));
    sort_at(m, o, decl::sort(c), p, indices)
}

fn param_tele(m: &mut M, o: Own) -> T {
    let s = nth_var(m, 0);
    subst_tele(m, o.lv, kid(o.d, 2), s)
}

fn over_dims(m: &mut M, mut n: usize, mut last: T) -> T {
    while n > 0 {
        let dim = mk0(m, DIMT, 0);
        last = mk2(m, PI, 0, dim, last);
        n -= 1;
    }
    last
}

/// Binds the fields.
fn over_fields(m: &mut M, o: Own, c: T, last: T) -> T {
    let ps = vars(m, decl::np(o.d), 0);
    let tele = con_tele(m, o, c, ps);
    chain(m, PI, tele, last)
}

/// `pis (conTele C)`.
fn over_con(m: &mut M, o: Own, c: T, last: T) -> T {
    let t = over_dims(m, decl::dims(c), last);
    let (t, params) = (over_fields(m, o, c, t), param_tele(m, o));
    chain(m, PI, params, t)
}

/// `bdryAt`, `pathConTy` and `conObligation`.
fn path_texts(m: &mut M, o: Own, c: T) -> (T, T, T) {
    let n = decl::dims(c);
    if n == 0 {
        return (none(), none(), none());
    }
    let (ps, xs, rs, nils) = (
        vars(m, decl::np(o.d), decl::nf(c) + n),
        vars(m, decl::nf(c), n),
        vars(m, n, 0),
        nth_var(m, 0),
    );
    let (u, _) = boundary(m, o, c, ps, xs, rs, nils, nils, nils);
    let (a, phi) = (con_result(m, o, c, n), face_at(m, o, c, rs));
    let sub = mk3(m, SUB, 0, a, phi, u);
    (u, over_con(m, o, c, a), over_con(m, o, c, sub))
}

/// The first `n` entries of the variable `i`.
fn entries(m: &mut M, n: usize, i: usize) -> T {
    let x = var(m, i);
    untuple(m, n, x)
}

fn con_row(m: &mut M, o: Own, k: usize) -> T {
    let c = shape::constructor(m, o.d, o.lv, k);
    let (np, nf) = (decl::np(o.d), decl::nf(c));
    let last = con_result(m, o, c, 0);
    let text = over_fields(m, o, c, last);
    let ps = entries(m, np, 0);
    let tele = con_tele(m, o, c, ps);
    let fields = tuple_type(m, tele);
    let (ps, xs) = (entries(m, np, 1), entries(m, nf, 0));
    let indices = targets(m, o, c, ps, xs);
    let target = tuple(m, indices);
    let (u, ty, obligation) = path_texts(m, o, c);
    let (ps, xs, h) = (vars(m, np, nf + 1), vars(m, nf, 1), var(m, 0));
    let s = env_of(m, ps);
    let hs = hypotheses(m, o, h, kid(c, 0), xs, s);
    let kids = [
        kid(c, 0),
        kid(c, 1),
        kid(c, 2),
        kid(c, 3),
        kid(c, 4),
        kid(c, 5),
        text,
        fields,
        target,
        u,
        ty,
        obligation,
        hs,
    ];
    node(m, LIST, aux(c), &kids)
}

fn con_rows(m: &mut M, o: Own) -> T {
    let mut out = buffer(m);
    let mut k = 0;
    while k < decl::nc(o.d) {
        out.push(con_row(m, o, k));
        k += 1;
    }
    finish(m, LIST, 0, out)
}

// The sorts.

fn index_tele(m: &mut M, o: Own, k: usize, ps: T) -> T {
    let s = env_of(m, ps);
    subst_tele(m, o.lv, kid(kid(o.d, 3), k), s)
}

/// `pis (familyTele k ps)`.
fn over_family(m: &mut M, o: Own, k: usize, ps: T, last: T) -> T {
    let p = tuple(m, ps);
    let (p, indices) = (up(m, p, decl::ni(o.d, k)), vars(m, decl::ni(o.d, k), 0));
    let x = sort_at(m, o, k, p, indices);
    let (last, tele) = (mk2(m, PI, 0, x, last), index_tele(m, o, k, ps));
    chain(m, PI, tele, last)
}

fn motive_types(m: &mut M, o: Own) -> T {
    let mut out = buffer(m);
    let mut k = 0;
    while k < decl::ns(o.d) {
        let ps = vars(m, decl::np(o.d), k);
        out.push(over_family(m, o, k, ps, o.kappa));
        k += 1;
    }
    finish(m, LIST, 0, out)
}

fn method_types(m: &mut M, o: Own, cons: T) -> T {
    let mut out = buffer(m);
    let mut k = 0;
    while k < len(cons) {
        let n = decl::ns(o.d) + k;
        let (ps, ms, qs) = (vars(m, decl::np(o.d), n), nth_var(m, n), nth_var(m, k));
        out.push(method_ty(m, o, kid(cons, k), k, ps, ms, qs));
        k += 1;
    }
    finish(m, LIST, 0, out)
}

fn env_tele(m: &mut M, o: Own, cons: T) -> T {
    let (a, b, c) = (
        param_tele(m, o),
        motive_types(m, o),
        method_types(m, o, cons),
    );
    let mut out = buffer(m);
    push_kids(&mut out, a, 0, len(a));
    push_kids(&mut out, b, 0, len(b));
    push_kids(&mut out, c, 0, len(c));
    finish(m, LIST, 0, out)
}

fn former_ty(m: &mut M, o: Own, k: usize) -> T {
    let (ps, s) = (vars(m, decl::np(o.d), 0), nth_var(m, 0));
    let (params, indices, last) = (
        param_tele(m, o),
        index_tele(m, o, k, ps),
        knot::subst(m, o.lv, kid(o.d, 1), s),
    );
    let t = chain(m, PI, indices, last);
    chain(m, PI, params, t)
}

fn elim_ty(m: &mut M, o: Own, shared: T, k: usize) -> T {
    let (n, ni) = (decl::ns(o.d) + decl::nc(o.d), decl::ni(o.d, k));
    let (motive, indices, x) = (var(m, n - k + ni), vars(m, ni, 1), var(m, 0));
    let motive = apps(m, motive, indices);
    let (last, ps) = (app(m, motive, x), vars(m, decl::np(o.d), n));
    let t = over_family(m, o, k, ps, last);
    chain(m, PI, shared, t)
}

fn sort_rows(m: &mut M, o: Own, shared: T) -> T {
    let mut out = buffer(m);
    let mut k = 0;
    while k < decl::ns(o.d) {
        let ps = entries(m, decl::np(o.d), 0);
        let tele = index_tele(m, o, k, ps);
        let (a, b, c) = (
            former_ty(m, o, k),
            elim_ty(m, o, shared, k),
            tuple_type(m, tele),
        );
        out.push(mk3(m, LIST, 0, a, b, c));
        k += 1;
    }
    finish(m, LIST, 0, out)
}

fn has_index(d: T) -> bool {
    let mut k = 0;
    while k < decl::ns(d) {
        if decl::ni(d, k) != 0 {
            return true;
        }
        k += 1;
    }
    false
}

fn has_dimension(d: T) -> bool {
    let mut k = 0;
    while k < decl::nc(d) {
        if decl::dims(decl::con(d, k)) != 0 {
            return true;
        }
        k += 1;
    }
    false
}

/// 1 if neither holds.
fn neither(m: &mut M, a: bool, b: bool) -> T {
    mk0(m, NAT, if a || b { 0 } else { 1 })
}

fn own(m: &mut M, d: T) -> Own {
    let n = decl::levels(d);
    let (lv, last) = (parameters(m, 0, n), parameters(m, n, n + 1));
    Own {
        d,
        lv,
        kappa: mk1(m, UNIV, 0, last),
    }
}

/// The row of a data declaration.
pub fn data(m: &mut M, raw: T) -> T {
    want(decl::ns(raw) > 0, INVALID_SIGNATURE);
    assert!(tag(kid(raw, 1)) == UNIV);
    let (o, id) = (own(m, raw), mk0(m, NAT, aux(raw)));
    knot::avoids(m, id, kid(raw, 2));
    knot::avoids(m, id, kid(raw, 3));
    let cons = con_rows(m, o);
    let shared = env_tele(m, o, cons);
    let (plain, closed) = (
        neither(m, has_index(raw), has_dimension(raw)),
        neither(m, has_index(raw), decl::np(raw) != 0),
    );
    let (params, last) = (param_tele(m, o), crate::level::zero(m));
    let (params, sorts, obligation) = (
        tuple_type(m, params),
        sort_rows(m, o, shared),
        chain(m, PI, shared, last),
    );
    let kids = [
        kid(raw, 0),
        kid(raw, 1),
        kid(raw, 2),
        kid(raw, 3),
        cons,
        plain,
        closed,
        params,
        sorts,
        obligation,
    ];
    node(m, LIST, aux(raw), &kids)
}

/// The row of a record declaration.
pub fn record(m: &mut M, raw: T) -> T {
    assert!(tag(kid(raw, 1)) == UNIV && len(kid(raw, 3)) == len(kid(raw, 4)));
    let nil = mk0(m, NIL, 0);
    let (ty, tele) = (
        chain(m, PI, kid(raw, 2), kid(raw, 1)),
        chain(m, PI, kid(raw, 4), nil),
    );
    let fields = mk2(m, RECTY, 0, kid(raw, 3), tele);
    want(closed(ty), UNBOUND_VARIABLE);
    want(loose(fields) <= decl::np(raw), UNBOUND_VARIABLE);
    let kids = [
        kid(raw, 0),
        kid(raw, 1),
        kid(raw, 2),
        kid(raw, 3),
        kid(raw, 4),
        ty,
        fields,
    ];
    node(m, LIST, aux(raw), &kids)
}
