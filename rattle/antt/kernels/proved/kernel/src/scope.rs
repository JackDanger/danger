// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checker's contexts, and premises under hypotheses.
use crate::cof;
use crate::prelude::*;

/// `types` holds the type of each variable that a `let` binds; the value of any other is a free variable, which holds its own.
/// Every name in the two is below `next`.
pub struct Scope {
    pub terms: Env,
    pub types: Env,
    pub next: u64,
}

/// The scope of a value's text, where the closure `types` (or none) has the types.
pub fn scope_of(m: &mut M, v: T, types: T) -> Scope {
    Scope {
        terms: enter(m, v),
        types: enter(m, types),
        next: above(top(v), types),
    }
}

pub fn end_scope(m: &mut M, s: Scope) {
    leave(m, s.terms);
    leave(m, s.types)
}

#[inline(always)]
pub fn define(s: &mut Scope, ty: T, v: T) {
    s.next = above(above(s.next, ty), v);
    bind(&mut s.terms, v);
    bind(&mut s.types, ty)
}

/// One more variable of the type `dom`, which is fresh for `other` too.
pub fn assume(m: &mut M, cx: T, s: &mut Scope, dom: T, other: T) -> T {
    let x = fvar(m, above(above(above(s.next, cx), dom), other), dom);
    define(s, none(), x);
    x
}

/// Takes the last variable away; `next` is as it was before that.
#[inline(always)]
pub fn forget(s: &mut Scope, next: u64) {
    s.terms.vals.pop();
    s.types.vals.pop();
    s.next = next
}

#[inline(always)]
pub fn type_of_index(s: &Scope, i: usize) -> T {
    let v = lookup(&s.terms, i);
    let ty = lookup(&s.types, i);
    if is_none(ty) {
        want(tag(v) == FVAR, UNBOUND_VARIABLE);
        kid(v, 0)
    } else {
        want(!is_none(v), UNBOUND_VARIABLE);
        ty
    }
}

/// The value of kid `i` of a text.
#[inline(always)]
pub fn val(m: &mut M, s: &Scope, t: T, i: usize) -> T {
    later(m, &s.terms, kid(t, i))
}

/// The head form of a type, which has to have this former.
#[inline(always)]
pub fn headed(m: &mut M, g: &G, cx: T, ty: T, k: u8, refusal: u8) -> T {
    if tag(ty) == k || k >= BINDERS && former(ty) == k {
        return ty;
    }
    let form = knot::whnf(m, g, cx, ty);
    want(tag(form) == k || k >= BINDERS && former(form) == k, refusal);
    form
}

#[inline(always)]
pub fn same_type(m: &mut M, g: &G, cx: T, found: T, ty: T, refusal: u8) {
    if !same(found, ty) {
        want(knot::conv_ty(m, g, cx, found, ty), refusal)
    }
}

fn agree(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) {
    if tag(ty) == PRE {
        want(knot::conv_ty(m, g, cx, a, b), BOUNDARY_MISMATCH)
    } else {
        want(knot::conv(m, g, cx, ty, a, b), BOUNDARY_MISMATCH)
    }
}

/// Two values are equal in `ty`, which may be PRE, where φ holds.
pub fn agree_under(m: &mut M, g: &G, cx: T, phi: T, ty: T, a: T, b: T) {
    let all = cof::clauses(m, cx, phi);
    let mut i = 0;
    while i < len(all) {
        agree(m, g, kid(all, i), ty, a, b);
        i += 1;
    }
}

/// The text has the type where φ holds.
pub fn check_under(m: &mut M, g: &G, cx: T, s: &mut Scope, phi: T, t: T, ty: T) {
    let all = cof::clauses(m, cx, phi);
    let mut i = 0;
    while i < len(all) {
        knot::check(m, g, kid(all, i), s, t, ty);
        i += 1;
    }
}

/// The text is a dimension (DIMT), a cofibration (COFT), or a type or pretype (PRE); the answer is its value.
pub fn checked_as(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, sort: u8) -> T {
    let ty = mk0(m, sort, 0);
    checked(m, g, cx, s, t, ty)
}

/// The text has the type; the answer is its value.
pub fn checked(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) -> T {
    knot::check(m, g, cx, s, t, ty);
    later(m, &s.terms, t)
}

/// The text is a type; the answer is its UNIV.
pub fn kan_type(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, refusal: u8) -> T {
    let k = knot::sort_of(m, g, cx, s, t);
    want(tag(k) == UNIV, refusal);
    k
}

/// `check`, with no call for a variable that has this very type.
#[inline(always)]
fn check_soon(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, ty: T) {
    if tag(t) != BVAR || !same(type_of_index(s, aux(t) as usize), ty) {
        knot::check(m, g, cx, s, t, ty)
    }
}

/// An argument for the Π that is written `p` in `e`. It is bound there, unless nothing names it.
#[inline(always)]
fn argument(m: &mut M, g: &G, cx: T, s: &mut Scope, a: T, e: &mut Env, p: T) {
    let dom = later(m, e, kid(p, 0));
    check_soon(m, g, cx, s, a, dom);
    let v = if mask(kid(p, 1)) % 2 == 1 {
        later(m, &s.terms, a)
    } else {
        none()
    };
    bind(e, v)
}

/// The kids of `t` from `i` on are arguments for as many Π as are written at the head of `p` in `e`: where they end, and what is left.
#[inline(always)]
pub fn run_of_arguments(
    m: &mut M,
    g: &G,
    cx: T,
    s: &mut Scope,
    t: T,
    mut i: usize,
    mut e: Env,
    mut p: T,
) -> (usize, T) {
    while i < len(t) && tag(p) == PI {
        argument(m, g, cx, s, kid(t, i), &mut e, p);
        p = kid(p, 1);
        i += 1;
    }
    let rest = later(m, &e, p);
    leave(m, e);
    (i, rest)
}

/// The kids of `t` from `i` on are arguments for a function of the type `ty`; the answer is the type of the application.
pub fn arguments(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mut i: usize, mut ty: T) -> T {
    while i < len(t) {
        let pi = headed(m, g, cx, ty, PI, EXPECTED_FUNCTION);
        let e = enter(m, pi);
        (i, ty) = run_of_arguments(m, g, cx, s, t, i, e, text(pi));
    }
    ty
}

/// The same where the Π are there with nothing computed, as in a telescope.
pub fn entries(m: &mut M, g: &G, cx: T, s: &mut Scope, t: T, mut i: usize, mut tele: T) -> T {
    while i < len(t) {
        let pi = expose(m, tele);
        want(former(pi) == PI, FIELD_MISMATCH);
        let e = enter(m, pi);
        (i, tele) = run_of_arguments(m, g, cx, s, t, i, e, text(pi));
    }
    tele
}
