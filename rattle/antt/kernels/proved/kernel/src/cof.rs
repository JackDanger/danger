// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cofibrations. A context `cx` is a value: a consistent conjunction of what is assumed.
//!
//! It is a HELD leaf, or `CAND [atoms, HELD]`, where `atoms` is TOP or `CAND [atoms, atom]`. An atom is a variable of 𝔽, or
//! `CEQ [x, r]`, which sends the class of the variable x to r.
use crate::prelude::*;
use store::{get, put};

/// Nothing is assumed.
pub fn outermost(m: &mut M) -> T {
    mk0(m, HELD, 0)
}

/// Every symbol is assumed, so that all seals are open.
pub fn unsealed(m: &mut M) -> T {
    mk0(m, HELD, 1)
}

#[inline(always)]
fn held(cx: T) -> T {
    if tag(cx) == CAND { kid(cx, 1) } else { cx }
}

/// The part of `cx` that can matter to values with these marks.
#[inline(always)]
pub fn narrow(cx: T, marks: u8) -> T {
    if advice::cof::has_atoms(marks) {
        cx
    } else {
        held(cx)
    }
}

/// 0, 1 or a variable of 𝕀.
#[inline(always)]
pub fn is_dim(r: T) -> bool {
    tag(r) == I0 || tag(r) == I1 || tag(r) == FVAR && tag(kid(r, 0)) == DIMT
}

/// The end or the variable that stands for the class of a dimension.
pub fn class_of(cx: T, mut r: T) -> T {
    assert!(is_dim(r));
    let mut rest = cx;
    while tag(rest) == CAND {
        let atom = kid(rest, 1);
        if tag(atom) == CEQ && same(kid(atom, 0), r) {
            r = kid(atom, 1);
            rest = cx;
        } else {
            rest = kid(rest, 0);
        }
    }
    r
}

/// Two dimensions are equal under `cx`.
#[inline(always)]
pub fn same_dim(cx: T, r: T, s: T) -> bool {
    same(class_of(cx, r), class_of(cx, s))
}

/// I0 or I1, if the dimension is that end under `cx`; else some other tag.
#[inline(always)]
pub fn end_of(cx: T, r: T) -> u8 {
    tag(class_of(cx, r))
}

fn is_assumed(mut cx: T, alpha: T) -> bool {
    while tag(cx) == CAND {
        if same(kid(cx, 1), alpha) {
            return true;
        }
        cx = kid(cx, 0);
    }
    false
}

/// Both sides of ∧ and ∨ are read, so that φ is known to be a cofibration.
fn truth(m: &mut M, cx: T, phi: T) -> bool {
    let phi = expose(m, phi);
    match tag(phi) {
        TOP => true,
        BOT => false,
        SYM => advice::cof::has(&mut m.adv, cx, aux(phi)),
        CEQ => same_dim(cx, kid(phi, 0), kid(phi, 1)),
        CAND => {
            let a = knot::holds(m, cx, kid(phi, 0));
            let b = knot::holds(m, cx, kid(phi, 1));
            a && b
        }
        COR => {
            let a = knot::holds(m, cx, kid(phi, 0));
            let b = knot::holds(m, cx, kid(phi, 1));
            a || b
        }
        FVAR => {
            want(tag(kid(phi, 0)) == COFT, EXPECTED_COFIBRATION);
            is_assumed(cx, phi)
        }
        _ => no!(EXPECTED_COFIBRATION),
    }
}

/// `cx` entails φ. What is no cofibration is refused.
pub fn holds(m: &mut M, cx: T, phi: T) -> bool {
    if advice::cof::is_small(&mut m.adv, cx, phi) {
        return truth(m, cx, phi);
    }
    let known = get(&m.memo, MEMO_HOLDS, cx, phi, none(), none());
    if !is_none(known) {
        return aux(known) == 1;
    }
    let it = truth(m, cx, phi);
    let answer = mk0(m, NAT, if it { 1 } else { 0 });
    put(&mut m.memo, MEMO_HOLDS, cx, phi, none(), none(), answer);
    it
}

fn with_atom(m: &mut M, cx: T, atom: T) -> T {
    let before = if tag(cx) == CAND {
        kid(cx, 0)
    } else {
        mk0(m, TOP, 0)
    };
    let atoms = mk2(m, CAND, 0, before, atom);
    mk2(m, CAND, 0, atoms, held(cx))
}

fn with_symbols(m: &mut M, cx: T, set: u64) -> T {
    let set = mk0(m, HELD, set);
    if tag(cx) == CAND {
        mk2(m, CAND, 0, kid(cx, 0), set)
    } else {
        set
    }
}

/// The clauses of `r = s`: one or none.
pub fn equate(m: &mut M, cx: T, r: T, s: T) -> T {
    let r = class_of(cx, r);
    let s = class_of(cx, s);
    if same(r, s) {
        return mk1(m, LIST, 0, cx);
    }
    let (from, to) = if advice::cof::is_later(r, s) {
        (r, s)
    } else {
        (s, r)
    };
    if tag(from) == I1 && tag(to) == I0 {
        return mk0(m, LIST, 0);
    }
    let atom = mk2(m, CEQ, 0, from, to);
    let inner = with_atom(m, cx, atom);
    mk1(m, LIST, 0, inner)
}

/// Appends the clauses of a LIST that are not there yet.
fn add_new(m: &mut M, out: &mut Vec<T>, more: T) {
    let before = out.len();
    let mut k = 0;
    while k < len(more) {
        let at = advice::cof::place(&mut m.adv, out, before, kid(more, k));
        if at >= out.len() || !same(out[at], kid(more, k)) {
            out.push(kid(more, k));
        }
        k += 1;
    }
}

fn of_both(m: &mut M, cx: T, phi: T, psi: T) -> T {
    let first = knot::clauses(m, cx, phi);
    let mut out = buffer(m);
    let mut k = 0;
    while k < len(first) {
        let more = knot::clauses(m, kid(first, k), psi);
        add_new(m, &mut out, more);
        k += 1;
    }
    finish(m, LIST, 0, out)
}

fn of_either(m: &mut M, cx: T, phi: T, psi: T) -> T {
    let first = knot::clauses(m, cx, phi);
    let second = knot::clauses(m, cx, psi);
    let mut out = buffer(m);
    add_new(m, &mut out, first);
    add_new(m, &mut out, second);
    finish(m, LIST, 0, out)
}

fn split(m: &mut M, cx: T, phi: T) -> T {
    let set = advice::cof::assume(&mut m.adv, cx, phi);
    if set != 0 {
        let inner = with_symbols(m, cx, set);
        return mk1(m, LIST, 0, inner);
    }
    let phi = expose(m, phi);
    if holds(m, cx, phi) {
        return mk1(m, LIST, 0, cx);
    }
    match tag(phi) {
        BOT => mk0(m, LIST, 0),
        CEQ => equate(m, cx, kid(phi, 0), kid(phi, 1)),
        COR => of_either(m, cx, kid(phi, 0), kid(phi, 1)),
        CAND => {
            if advice::cof::right_first(phi) {
                of_both(m, cx, kid(phi, 1), kid(phi, 0))
            } else {
                of_both(m, cx, kid(phi, 0), kid(phi, 1))
            }
        }
        _ => {
            let inner = with_atom(m, cx, phi);
            mk1(m, LIST, 0, inner)
        }
    }
}

/// A LIST of consistent contexts that each entail `cx` and φ, and that together cover them.
pub fn clauses(m: &mut M, cx: T, phi: T) -> T {
    let known = get(&m.memo, MEMO_CLAUSES, cx, phi, none(), none());
    if !is_none(known) {
        return known;
    }
    let all = split(m, cx, phi);
    put(&mut m.memo, MEMO_CLAUSES, cx, phi, none(), none(), all);
    all
}

/// ψ holds wherever `cx` and φ do.
pub fn entails(m: &mut M, cx: T, phi: T, psi: T) -> bool {
    let all = clauses(m, cx, phi);
    let mut k = 0;
    while k < len(all) {
        if !holds(m, kid(all, k), psi) {
            return false;
        }
        k += 1;
    }
    true
}

/// Each entails the other under `cx`.
pub fn equivalent(m: &mut M, cx: T, phi: T, psi: T) -> bool {
    same(phi, psi) || entails(m, cx, phi, psi) && entails(m, cx, psi, phi)
}
