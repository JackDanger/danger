// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of conversion: congruence and η. Their premises go back to `conv::eq`.
use crate::conv_base::*;
use crate::prelude::*;
use crate::{cof, conv_cube, data, decl, eval, native, type_of};

/// The head form of the type of `a` and `b`, or none.
pub fn made(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> T {
    let found = if tag(ty) == HOW {
        knot::type_of(m, g, cx, kid(ty, 0))
    } else if !is_none(ty) {
        ty
    } else {
        knot::type_of(m, g, cx, if advice::conv::is_neutral(a) { a } else { b })
    };
    if is_none(found) {
        return found;
    }
    knot::whnf(m, g, cx, found)
}

// η.

/// The domain of a Π, exposed if it is [φ].
fn domain(m: &mut M, pi: T) -> T {
    let dom = part(m, pi, 0);
    if former(dom) == PRF {
        expose(m, dom)
    } else {
        dom
    }
}

fn eta_pi(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    let dom = domain(m, ty);
    if tag(dom) == PRF {
        let x = mk0(m, STAR, 0);
        let (cod, p, q) = (inst(m, ty, 1, x), app(m, a, x), app(m, b, x));
        return under(m, g, cx, kid(dom, 0), given(cod), p, q);
    }
    let x = fresh(m, cx, dom, ty, a, b);
    let (cod, p, q) = (inst(m, ty, 1, x), app(m, a, x), app(m, b, x));
    knot::eq(m, g, cx, given(cod), p, q)
}

fn eta_ext(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    let z = fresh_dim(m, cx, ty, a, b);
    let (family, p, q) = (
        inst(m, ty, 0, z),
        mk2(m, EAPP, 0, a, z),
        mk2(m, EAPP, 0, b, z),
    );
    knot::eq(m, g, cx, given(family), p, q)
}

fn eta_sub(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    if cof::holds(m, cx, kid(ty, 1)) {
        return true;
    }
    let (p, q) = (mk1(m, OUTS, 0, a), mk1(m, OUTS, 0, b));
    knot::eq(m, g, cx, given(kid(ty, 0)), p, q)
}

fn eta_field(m: &mut M, g: &G, cx: T, rt: T, a: T, b: T, k: usize) -> bool {
    let l = data::label(rt, k);
    let (p, q) = (mk1(m, PROJ, l, a), mk1(m, PROJ, l, b));
    let (x, y) = (knot::opened(m, g, cx, p), knot::opened(m, g, cx, q));
    let ty = if advice::conv::needs_type(x, y) {
        given(data::entry(m, rt, a, k))
    } else {
        none()
    };
    knot::eq_opened(m, g, cx, ty, x, y)
}

fn eta_record(m: &mut M, g: &G, cx: T, rt: T, a: T, b: T) -> bool {
    let mut k = 0;
    while k < data::width(rt) {
        if !eta_field(m, g, cx, rt, a, b, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// A type in head form as a Π, an extension type, a subtype or a record type; else none.
fn negative(m: &mut M, g: &G, cx: T, ty: T) -> T {
    if former(ty) == PI || former(ty) == EXT || tag(ty) == SUB {
        ty
    } else {
        data::record_type(m, g, cx, ty)
    }
}

/// A type in head form is a sort of a declaration with no constructor and no index (E5).
fn is_empty(m: &mut M, g: &G, ty: T) -> bool {
    let x = data::head(ty);
    if tag(x) != DATA || data::is_open(g, aux(x) / PAIR) {
        return false;
    }
    let d = data::declaration_of(m, g, x);
    decl::nc(d) == 0
        && decl::is_plain(d)
        && data::count(ty) == decl::np(d) + decl::ni(d, (aux(x) % PAIR) as usize)
}

/// The rules that go by the type, which is in head form.
#[inline(never)]
pub fn eta(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    if tag(ty) == VTY || tag(ty) == FCOM {
        return conv_cube::eta(m, g, cx, ty, a, b);
    }
    if is_empty(m, g, ty) {
        return true;
    }
    let ty = negative(m, g, cx, ty);
    if former(ty) == PI {
        eta_pi(m, g, cx, ty, a, b)
    } else if former(ty) == EXT {
        eta_ext(m, g, cx, ty, a, b)
    } else if tag(ty) == SUB {
        eta_sub(m, g, cx, ty, a, b)
    } else {
        is_record_type(ty) && eta_record(m, g, cx, ty, a, b)
    }
}

/// Two variables of the type are equal, so any two elements are.
#[inline(never)]
pub fn one_element(m: &mut M, g: &G, cx: T, ty: T) -> bool {
    if is_empty(m, g, ty) {
        return true;
    }
    let ty = negative(m, g, cx, ty);
    if is_none(ty) {
        return false;
    }
    let x = fresh(m, cx, ty, ty, ty, ty);
    let y = fresh(m, cx, ty, x, x, x);
    knot::eq_opened(m, g, cx, none(), x, y)
}

// Arguments and fields. A type is made only for two that may both be introductions.

/// The type of kid `k` of an application, or none.
#[inline(never)]
fn argument_type(m: &mut M, g: &G, cx: T, a: T, k: usize) -> T {
    let pi = knot::type_of(m, g, cx, kid(a, 0));
    if is_none(pi) {
        return pi;
    }
    let rest = type_of::along(m, g, cx, pi, a, 1, k);
    if is_none(rest) {
        return rest;
    }
    let rest = knot::whnf(m, g, cx, rest);
    if former(rest) == PI {
        given(part(m, rest, 0))
    } else {
        none()
    }
}

/// The types of the fields of a CON or a REC of the type `ty`, as the domains of a chain of PI; or none.
fn field_types(m: &mut M, g: &G, cx: T, ty: T, a: T) -> T {
    let of = made(m, g, cx, ty, a, a);
    if is_none(of) {
        of
    } else if tag(a) == CON {
        data::con_type(m, g, of, aux(a))
    } else {
        let rt = data::record_type(m, g, cx, of);
        if is_none(rt) { rt } else { data::telescope(rt) }
    }
}

/// The domain of such a chain that comes after the kids of `a` from `j` up to `k`.
fn domain_after(m: &mut M, chain: T, a: T, mut j: usize, k: usize) -> T {
    let mut e = enter(m, chain);
    let mut t = text(chain);
    while tag(t) != PI || j != k {
        if tag(t) == PI {
            bind(&mut e, kid(a, j));
            t = kid(t, 1);
            j += 1;
        } else {
            let rest = later(m, &e, t);
            let pi = expose(m, rest);
            assert!(former(pi) == PI);
            e = enter(m, pi);
            t = text(pi);
        }
    }
    let dom = later(m, &e, kid(t, 0));
    leave(m, e);
    dom
}

/// The type of kid `k` of a CON or a REC of the type `ty`, or of an application; or none.
#[inline(never)]
fn kid_type(m: &mut M, g: &G, cx: T, ty: T, a: T, from: usize, k: usize) -> T {
    if tag(a) != CON && tag(a) != REC {
        return argument_type(m, g, cx, a, k);
    }
    let chain = field_types(m, g, cx, ty, a);
    if is_none(chain) {
        return chain;
    }
    given(domain_after(m, chain, a, from, k))
}

/// Kid `k` of each side, opened, and their type.
#[inline(always)]
fn opened_kids(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, k: usize) -> (T, T, T) {
    let (x, y) = (
        knot::opened(m, g, cx, kid(a, k)),
        knot::opened(m, g, cx, kid(b, k)),
    );
    let of = if advice::conv::needs_type(x, y) {
        kid_type(m, g, cx, ty, a, from, k)
    } else {
        none()
    };
    (x, y, of)
}

#[inline(always)]
fn one_kid(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, k: usize) -> bool {
    if same(kid(a, k), kid(b, k)) {
        return true;
    }
    let (x, y, of) = opened_kids(m, g, cx, ty, a, b, from, k);
    advice::conv::at_kid(&mut m.adv, a, k);
    knot::eq_opened(m, g, cx, of, x, y)
}

/// The kids from `from` on, but for `skip`.
fn kids(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T, from: usize, skip: usize) -> bool {
    let mut k = from;
    while k < len(a) {
        if k != skip && !one_kid(m, g, cx, ty, a, b, from, k) {
            return false;
        }
        k += 1;
    }
    true
}

// Neutrals.

/// It is written as eliminations of a variable or a constant, so it has one type.
fn infers(mut t: T) -> bool {
    while tag(t) == APP || tag(t) == CASES || tag(t) == PROJ || is_closure(t) {
        t = kid(t, 0);
    }
    tag(t) == FVAR || (tag(t) >= DEF && tag(t) <= ELIM)
}

/// Two neutrals have one type, and are equal at it.
fn functions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    let (p, q) = (knot::type_of(m, g, cx, a), knot::type_of(m, g, cx, b));
    if is_none(p) || is_none(q) || !knot::eq(m, g, cx, none(), p, q) {
        return false;
    }
    let (x, y) = (knot::whnf(m, g, cx, a), knot::whnf(m, g, cx, b));
    knot::eq_opened(m, g, cx, given(p), x, y)
}

/// The heads of two applications. Two fields of calls that are met again under other arguments are compared once, as functions.
fn applied(m: &mut M, g: &G, cx: T, whole: T, a: T, b: T) -> bool {
    if knot::spines(m, g, cx, a, b) {
        return true;
    }
    if !advice::conv::met_again(&mut m.adv, whole, a, b) {
        return false;
    }
    let cx = cof::narrow(cx, marks(a) | marks(b));
    let yes = functions(m, g, cx, a, b);
    advice::conv::compared(&mut m.adv);
    if yes {
        store::put(&mut m.memo, MEMO_SPINES, cx, a, b, none(), a);
    }
    yes
}

/// Two APP or two CASES of one length. A scrutinee that is neutral comes first, and is not unfolded.
fn applications(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    let at = eval::principal_at(g, a);
    if at > 0 && at < len(a) && advice::conv::by_spines(g, kid(a, 0), kid(a, at), kid(b, at)) {
        knot::spines(m, g, cx, kid(a, at), kid(b, at))
            && knot::spines(m, g, cx, kid(a, 0), kid(b, 0))
            && kids(m, g, cx, none(), a, b, 1, at)
    } else {
        applied(m, g, cx, a, kid(a, 0), kid(b, 0)) && kids(m, g, cx, none(), a, b, 1, 0)
    }
}

/// Congruence on two neutrals, whose types are not known to be equal.
pub fn neutrals(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    let k = tag(a);
    if k != tag(b) || len(a) != len(b) {
        false
    } else if k == APP || k == CASES {
        applications(m, g, cx, a, b)
    } else if k >= DEF && k <= ELIM {
        conv_cube::one_instance(a, b)
    } else if k == PROJ {
        aux(a) == aux(b) && knot::spines(m, g, cx, kid(a, 0), kid(b, 0))
    } else if k == EAPP {
        cof::same_dim(cx, kid(a, 1), kid(b, 1)) && knot::spines(m, g, cx, kid(a, 0), kid(b, 0))
    } else if k == OUTS {
        knot::spines(m, g, cx, kid(a, 0), kid(b, 0))
    } else {
        conv_cube::neutrals(m, g, cx, a, b)
    }
}

/// The same of two principals, remembered.
pub fn spines(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    if same(a, b) && infers(a) {
        return true;
    }
    let cx = cof::narrow(cx, marks(a) | marks(b));
    if !is_none(store::get(&m.memo, MEMO_SPINES, cx, a, b, none())) {
        return true;
    }
    if advice::conv::apart(&mut m.adv, cx, a, b) {
        return false;
    }
    let (x, y) = (expose(m, a), expose(m, b));
    if !neutrals(m, g, cx, x, y) {
        advice::conv::found_apart(&mut m.adv, cx, a, b);
        return false;
    }
    store::put(&mut m.memo, MEMO_SPINES, cx, a, b, none(), a);
    true
}

// Head forms.

fn pis(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    let (dom, other) = (domain(m, a), domain(m, b));
    if !knot::eq(m, g, cx, none(), dom, other) {
        return false;
    }
    if tag(dom) == PRF {
        let x = mk0(m, STAR, 0);
        let (p, q) = (inst(m, a, 1, x), inst(m, b, 1, x));
        return under(m, g, cx, kid(dom, 0), none(), p, q);
    }
    let x = fresh(m, cx, dom, a, a, b);
    let (p, q) = (inst(m, a, 1, x), inst(m, b, 1, x));
    knot::eq(m, g, cx, none(), p, q)
}

/// Two telescopes.
pub fn telescopes(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    if same(a, b) {
        return true;
    }
    let (a, b) = (expose(m, a), expose(m, b));
    if former(a) != PI || former(b) != PI {
        return tag(a) == NIL && tag(b) == NIL;
    }
    let (dom, other) = (part(m, a, 0), part(m, b, 0));
    if !knot::eq(m, g, cx, none(), dom, other) {
        return false;
    }
    let x = fresh(m, cx, dom, a, a, b);
    let (p, q) = (inst(m, a, 1, x), inst(m, b, 1, x));
    knot::telescopes(m, g, cx, p, q)
}

/// Of two RECTY or TUPLETY.
fn same_labels(a: T, b: T) -> bool {
    let mut k = 0;
    while k < data::width(a) && k < data::width(b) && data::label(a, k) == data::label(b, k) {
        k += 1;
    }
    k == data::width(a) && k == data::width(b)
}

/// `A [φ ↦ u]` and `B [ψ ↦ v]`.
fn boundaries(m: &mut M, g: &G, cx: T, a: T, phi: T, u: T, b: T, psi: T, v: T) -> bool {
    knot::eq(m, g, cx, none(), a, b)
        && cof::equivalent(m, cx, phi, psi)
        && under(m, g, cx, phi, given(a), u, v)
}

fn extensions(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    let z = fresh_dim(m, cx, a, a, b);
    let (p, phi, u) = (inst(m, a, 0, z), inst(m, a, 1, z), inst(m, a, 2, z));
    let (q, psi, v) = (inst(m, b, 0, z), inst(m, b, 1, z), inst(m, b, 2, z));
    boundaries(m, g, cx, p, phi, u, q, psi, v)
}

fn is_record_type(v: T) -> bool {
    tag(v) == RECTY || tag(v) == TUPLETY
}

/// Two head forms that are neither neutral nor introductions with η.
#[inline(never)]
pub fn heads(m: &mut M, g: &G, cx: T, a: T, b: T) -> bool {
    if former(a) == PI {
        former(b) == PI && pis(m, g, cx, a, b)
    } else if former(a) == EXT {
        former(b) == EXT && aux(text(a)) == aux(text(b)) && extensions(m, g, cx, a, b)
    } else if is_record_type(a) {
        is_record_type(b)
            && same_labels(a, b)
            && knot::telescopes(m, g, cx, data::telescope(a), data::telescope(b))
    } else if tag(a) != tag(b) {
        false
    } else {
        match tag(a) {
            UNIV => conv_cube::one_instance(a, b),
            PRF => cof::equivalent(m, cx, kid(a, 0), kid(b, 0)),
            SUB => boundaries(
                m,
                g,
                cx,
                kid(a, 0),
                kid(a, 1),
                kid(a, 2),
                kid(b, 0),
                kid(b, 1),
                kid(b, 2),
            ),
            _ => conv_cube::heads(m, g, cx, a, b),
        }
    }
}

#[inline(never)]
fn peeled(m: &mut M, g: &G, v: T) -> T {
    if native::is_literal(v) {
        native::peel(m, g, v)
    } else {
        v
    }
}

/// Two literals, CON or REC.
pub fn fields(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
    if native::is_literal(a) && native::is_literal(b) {
        return native::equal(a, b);
    }
    let (a, b) = (peeled(m, g, a), peeled(m, g, b));
    if tag(a) != tag(b) || len(a) != len(b) {
        false
    } else if tag(a) == CON {
        aux(a) == aux(b) && kids(m, g, cx, ty, a, b, 0, len(a))
    } else {
        tag(a) == REC && kids(m, g, cx, ty, a, b, 1, 0)
    }
}

/// What tells the type of `x` and `y`, to which `a` and `b` were computed.
#[inline(always)]
pub fn told(m: &mut M, ty: T, a: T, b: T, x: T, y: T) -> T {
    if is_none(ty) && advice::conv::needs_type(x, y) {
        mk1(m, HOW, 0, if advice::conv::is_neutral(a) { a } else { b })
    } else {
        ty
    }
}

/// `fields`, for a long chain such as a numeral or a list: it goes down the last fields in a loop, for as long as advice says.
#[inline(never)]
pub fn links(m: &mut M, g: &G, cx: T, mut ty: T, mut a: T, mut b: T) -> bool {
    loop {
        let (p, q) = (peeled(m, g, a), peeled(m, g, b));
        if tag(p) != CON || tag(p) != tag(q) || aux(p) != aux(q) || len(p) != len(q) {
            return false;
        }
        if len(p) == 0 {
            return true;
        }
        let k = len(p) - 1;
        if !kids(m, g, cx, ty, p, q, 0, k) {
            return false;
        }
        if same(kid(p, k), kid(q, k)) {
            return true;
        }
        let (x, y, of) = opened_kids(m, g, cx, ty, p, q, 0, k);
        if !advice::conv::begin_link(&mut m.adv, &m.memo, g, cx, of, x, y) {
            return knot::eq_opened(m, g, cx, of, x, y);
        }
        a = knot::whnf(m, g, cx, x);
        b = knot::whnf(m, g, cx, y);
        if !advice::conv::end_link(&mut m.adv, a, b) {
            return knot::eq_opened(m, g, cx, of, x, y);
        }
        ty = told(m, of, x, y, a, b);
    }
}

/// Two dimensions or two cofibrations.
#[inline(never)]
pub fn atoms(m: &mut M, cx: T, a: T, b: T) -> bool {
    let k = if tag(a) == FVAR { tag(kid(a, 0)) } else { NONE };
    if k == DIMT || tag(a) == I0 || tag(a) == I1 {
        cof::same_dim(cx, a, b)
    } else {
        (k == COFT || (tag(a) >= TOP && tag(a) <= HELD)) && cof::equivalent(m, cx, a, b)
    }
}
