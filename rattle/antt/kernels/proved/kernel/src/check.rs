// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules: introductions are checked, eliminations inferred. A refusal does not return.
use crate::check_cube::*;
use crate::check_data::*;
use crate::prelude::*;
use crate::scope::*;
use crate::{cof, data, globals, level, native};
use store::{get, put};

// Sorts. The sort of a type is its UNIV, and that of a pretype PRE.

/// A Π over what is no type, whose domain has been checked.
fn sort_of_product(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, dom: T) -> T {
    let (next, pre) = (s.next, mk0(m, PRE, 0));
    assume(m, cx, s, dom, dom);
    body(m, g, cx, s, dom, kid(t, 1), pre);
    forget(s, next);
    pre
}

/// A text under a variable of `dom`, which may be a hypothesis.
#[inline(always)]
fn body(m: &mut M, g: &G, cx: T, s: &mut Scope, dom: T, t: T, ty: T) {
    if former(dom) == PRF {
        let prf = expose(m, dom);
        assert!(tag(prf) == PRF);
        check_under(m, g, cx, s, kid(prf, 0), t, ty)
    } else {
        knot::check(m, g, cx, s, t, ty)
    }
}

/// The sort of a domain; SORT of 𝕀, 𝔽 and [φ].
fn sort_of_domain(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    if tag(t) == PRF {
        checked_as(m, g, cx, s, kid(t, 0), COFT);
    } else if tag(t) != DIMT && tag(t) != COFT {
        return knot::sort_of(m, g, cx, s, t);
    }
    mk0(m, SORT, 0)
}

fn sort_of_pi(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let first = sort_of_domain(m, g, cx, s, kid(t, 0));
    let (next, dom) = (s.next, val(m, s, t, 0));
    if tag(first) != UNIV {
        return sort_of_product(m, g, cx, s, t, dom);
    }
    assume(m, cx, s, dom, dom);
    let rest = knot::sort_of(m, g, cx, s, kid(t, 1));
    forget(s, next);
    if tag(rest) == UNIV {
        level::max(m, first, rest)
    } else {
        rest
    }
}

/// The telescope has `n` entries, which are types; the answer is the least UNIV of them all.
fn telescope(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, n: usize) -> T {
    advice::stack(&m.adv);
    if n == 0 {
        assert!(tag(t) == NIL);
        return level::zero(m);
    }
    assert!(tag(t) == PI);
    let first = kan_type(m, g, cx, s, kid(t, 0), EXPECTED_TYPE);
    let (next, dom) = (s.next, val(m, s, t, 0));
    assume(m, cx, s, dom, dom);
    let rest = telescope(m, g, cx, s, kid(t, 1), n - 1);
    forget(s, next);
    level::max(m, first, rest)
}

/// The labels differ: advice gives the place of each in their order, and a label is found again at its place.
pub fn distinct(labels: T) {
    let order = advice::check::order(labels);
    assert!(order.len() == len(labels));
    let mut i = 0;
    while i < len(labels) {
        assert!(order[i] < len(labels));
        if i > 0 {
            want(
                aux(kid(labels, order[i - 1])) < aux(kid(labels, order[i])),
                INVALID_RECORD_TYPE,
            )
        }
        i += 1;
    }
}

fn sort_of_term(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = knot::infer(m, g, cx, s, t);
    let k = headed(m, g, cx, ty, UNIV, EXPECTED_TYPE);
    assert!(top(k) == 0);
    k
}

fn sort_rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    match tag(t) {
        PI => sort_of_pi(m, g, cx, s, t),
        SUB => sort_of_sub(m, g, cx, s, t),
        SPLIT => sort_of_split(m, g, cx, s, t),
        DATA1 => crate::check_open::sort_of_data(m, g, cx, s, t),
        _ => no!(EXPECTED_TYPE),
    }
}

// Inference.

/// The levels of a constant, and its type as a text under them.
#[inline(always)]
fn declared(m: &mut M, g: &G, s: &Scope, c: T) -> (T, T) {
    assert!(!is_none(kid(c, 0)));
    (
        level::put_in(m, s.terms.lv, kid(c, 0)),
        globals::type_text(m, g, c),
    )
}

#[inline(never)]
fn constant(m: &mut M, g: &G, s: &Scope, t: T) -> T {
    let (lv, ty) = declared(m, g, s, t);
    at_levels(m, lv, ty)
}

/// An application of a constant, whose type is read where it stands.
fn infer_call(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let (lv, ty) = declared(m, g, s, kid(t, 0));
    let e = empty(m, lv);
    let (i, rest) = run_of_arguments(m, g, cx, s, t, 1, e, ty);
    arguments(m, g, cx, s, t, i, rest)
}

#[inline(never)]
fn infer_app(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    if advice::check::is_constant(kid(t, 0)) {
        return infer_call(m, g, cx, s, t);
    }
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    arguments(m, g, cx, s, t, 1, ty)
}

#[inline(never)]
fn infer_proj(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = knot::infer(m, g, cx, s, kid(t, 0));
    let (ty, r) = (knot::whnf(m, g, cx, ty), val(m, s, t, 0));
    let field = data::field_type(m, g, cx, ty, r, aux(t));
    want(!is_none(field), EXPECTED_RECORD);
    field
}

/// Of [type, term, …].
#[inline(never)]
fn infer_the(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    let ty = checked_as(m, g, cx, s, kid(t, 0), PRE);
    knot::check(m, g, cx, s, kid(t, 1), ty);
    ty
}

fn infer_univ(m: &mut M, s: &Scope, t: T) -> T {
    let u = later(m, &s.terms, t);
    let u = expose(m, u);
    assert!(tag(u) == UNIV);
    level::succ(m, u)
}

fn infer_literal(m: &mut M, g: &G, cx: T, s: &Scope, t: T) -> T {
    let v = later(m, &s.terms, t);
    let v = expose(m, v);
    native::infer(m, g, cx, v)
}

/// Both kids are dimensions, or both cofibrations.
fn infer_cof(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, sort: u8) -> T {
    let ty = mk0(m, sort, 0);
    knot::check(m, g, cx, s, kid(t, 0), ty);
    knot::check(m, g, cx, s, kid(t, 1), ty);
    mk0(m, COFT, 0)
}

fn infer_rec_ty(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    distinct(kid(t, 0));
    telescope(m, g, cx, s, kid(t, 1), len(kid(t, 0)))
}

#[inline(never)]
fn infer_rare(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    match tag(t) {
        UNIV => infer_univ(m, s, t),
        PI => kan_type(m, g, cx, s, t, TYPE_MISMATCH),
        RECTY => infer_rec_ty(m, g, cx, s, t),
        NAT | BIG | CHAR | STR => infer_literal(m, g, cx, s, t),
        I0 | I1 => mk0(m, DIMT, 0),
        TOP | BOT | SYM => mk0(m, COFT, 0),
        CEQ => infer_cof(m, g, cx, s, t, DIMT),
        CAND | COR => infer_cof(m, g, cx, s, t, COFT),
        OUTS => infer_out_s(m, g, cx, s, t),
        EXT => infer_ext(m, g, cx, s, t),
        EAPP => infer_eapp(m, g, cx, s, t),
        COE => infer_coe(m, g, cx, s, t),
        HCOM => infer_hcom(m, g, cx, s, t),
        VTY => infer_v(m, g, cx, s, t),
        VPROJ => infer_vproj(m, g, cx, s, t),
        CAP => infer_cap(m, g, cx, s, t),
        _ => infer_data(m, g, cx, s, t),
    }
}

#[inline(always)]
fn infer_rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    match tag(t) {
        APP | CASES => infer_app(m, g, cx, s, t),
        DEF | RECORD | DATA | PATHCON | ELIM => constant(m, g, s, t),
        PROJ => infer_proj(m, g, cx, s, t),
        THE => infer_the(m, g, cx, s, t),
        _ => infer_rare(m, g, cx, s, t),
    }
}

// Checking.

/// The φ of `λ[φ].` is the one that its type asks for.
fn written_face(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, dom: T) {
    let (phi, prf) = (checked_as(m, g, cx, s, kid(t, 0), COFT), expose(m, dom));
    want(cof::equivalent(m, cx, phi, kid(prf, 0)), TYPE_MISMATCH)
}

/// A LAM or a LAMP, whose body is kid `at`.
fn check_lam(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, at: usize, ty: T) {
    let pi = headed(m, g, cx, ty, PI, EXPECTED_FUNCTION);
    let (next, dom) = (s.next, part(m, pi, 0));
    advice::check::binder_fits(t, former(dom));
    if at == 1 {
        written_face(m, g, cx, s, t, dom)
    }
    let x = assume(m, cx, s, dom, pi);
    let cod = inst(m, pi, 1, x);
    body(m, g, cx, s, dom, kid(t, at), cod);
    forget(s, next)
}

#[expect(unused_variables)]
fn check_star(m: &mut M, g: &G, cx: T, ty: T) {
    let prf = expose(m, ty);
    want(tag(prf) == PRF, CANNOT_INFER);
    want(cof::holds(m, cx, kid(prf, 0)), COFIBRATION_NOT_ENTAILED)
}

fn check_rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    match tag(t) {
        LAM => check_lam(m, g, cx, s, t, 0, ty),
        LAMP => check_lam(m, g, cx, s, t, 1, ty),
        CON => check_con(m, g, cx, s, t, ty),
        REC => check_rec(m, g, cx, s, t, ty),
        TUPLE => check_tuple(m, g, cx, s, t, ty),
        STAR => check_star(m, g, cx, ty),
        ELAM => check_elam(m, g, cx, s, t, ty),
        INS => check_in_s(m, g, cx, s, t, ty),
        SPLIT => check_system(m, g, cx, s, t, ty),
        VIN => check_vin(m, g, cx, s, t, ty),
        BOX => check_box(m, g, cx, s, t, ty),
        _ => no!(COFIBRATION_NOT_ENTAILED),
    }
}

// The three judgments. A mode is none (infer), SORT (find the sort), or the type that is asked; the answer is the type or sort.

fn judge_let(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mode: T) -> T {
    let ty = infer_the(m, g, cx, s, t);
    let (next, v) = (s.next, val(m, s, t, 1));
    define(s, ty, v);
    let answer = if is_none(mode) {
        knot::infer(m, g, cx, s, kid(t, 2))
    } else if tag(mode) == SORT {
        knot::sort_of(m, g, cx, s, kid(t, 2))
    } else {
        knot::check(m, g, cx, s, kid(t, 2), mode);
        mode
    };
    forget(s, next);
    answer
}

#[inline(always)]
fn rule(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mode: T) -> T {
    if tag(t) == LET {
        judge_let(m, g, cx, s, t, mode)
    } else if is_none(mode) {
        infer_rule(m, g, cx, s, t)
    } else if tag(mode) == SORT {
        sort_rule(m, g, cx, s, t)
    } else {
        check_rule(m, g, cx, s, t, mode);
        mode
    }
}

/// The judgment in the scope of just the variables that the text names, where its answer is kept.
#[inline(never)]
fn remembered(m: &mut M, g: &G, cx: T, s: &Scope, t: T, mode: T) -> T {
    let (v, types) = (close(m, &s.terms, t), close(m, &s.types, t));
    let cx = cof::narrow(cx, marks(v) | marks(types) | marks(mode));
    let known = get(&m.memo, MEMO_CHECK, cx, v, types, mode);
    if !is_none(known) {
        return known;
    }
    let mut own = scope_of(m, v, types);
    let answer = rule(m, g, cx, &mut own, text(v), mode);
    end_scope(m, own);
    put(&mut m.memo, MEMO_CHECK, cx, v, types, mode, answer);
    answer
}

#[inline(always)]
fn once(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mode: T) -> T {
    if advice::check::worth(&mut m.adv, t) {
        remembered(m, g, cx, s, t, mode)
    } else {
        rule(m, g, cx, s, t, mode)
    }
}

#[inline(always)]
pub fn infer(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    if tag(t) == BVAR {
        type_of_index(s, aux(t) as usize)
    } else {
        infer_node(m, g, cx, s, t)
    }
}

#[inline(never)]
fn infer_node(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    once(m, g, cx, s, t, none())
}

pub fn sort_of(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T) -> T {
    if advice::check::is_form(t) {
        let mode = mk0(m, SORT, 0);
        once(m, g, cx, s, t, mode)
    } else {
        sort_of_term(m, g, cx, s, t)
    }
}

/// `ty` may be PRE.
pub fn check(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    if tag(ty) == PRE {
        sort_of(m, g, cx, s, t);
    } else if advice::check::is_checked(t, ty) {
        assert!(!is_none(ty) && tag(ty) != SORT);
        once(m, g, cx, s, t, ty);
    } else {
        let found = infer(m, g, cx, s, t);
        same_type(m, g, cx, found, ty, TYPE_MISMATCH)
    }
}

/// The closed text `ty` is a type (the answer is its UNIV) or a pretype (PRE).
pub fn is_type(m: &mut M, g: &G, cx: T, ty: T) -> T {
    let mut s = scope_of(m, none(), none());
    let k = sort_of(m, g, cx, &mut s, ty);
    end_scope(m, s);
    k
}

/// The closed text `t` is an element of the closed text `ty`, which is known to be a type or pretype.
pub fn element(m: &mut M, g: &G, cx: T, ty: T, t: T) {
    let mut s = scope_of(m, none(), none());
    let ty = later(m, &s.terms, ty);
    check(m, g, cx, &mut s, t, ty);
    end_scope(m, s)
}

/// `ty` is a type or pretype, and `t` an element.
pub fn definition(m: &mut M, g: &G, cx: T, ty: T, t: T) {
    is_type(m, g, cx, ty);
    element(m, g, cx, ty, t)
}
