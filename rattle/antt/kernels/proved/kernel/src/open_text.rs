// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Substitution into open texts, carried out at once. A substitution is a LIST node, whose aux says how it was made.
use crate::level;
use crate::prelude::*;
use store::{get, put};

pub fn var(m: &mut M, i: usize) -> T {
    mk0(m, BVAR, i as u64)
}

pub fn number(m: &mut M, n: usize) -> T {
    mk0(m, NAT, n as u64)
}

/// `shiftN n`.
pub fn shift(m: &mut M, n: usize) -> T {
    let n = number(m, n);
    mk1(m, LIST, 0, n)
}

/// `a ∷ σ`.
pub fn cons(m: &mut M, a: T, s: T) -> T {
    mk2(m, LIST, 1, a, s)
}

/// `σ ⨟ shiftN n`.
pub fn after(m: &mut M, s: T, n: usize) -> T {
    let n = number(m, n);
    mk2(m, LIST, 2, n, s)
}

/// `nth vs`.
pub fn nth(m: &mut M, vs: T) -> T {
    mk1(m, LIST, 3, vs)
}

/// `nth (vars n)`; with 0, NIL for all.
pub fn nth_var(m: &mut M, n: usize) -> T {
    let n = number(m, n);
    mk1(m, LIST, 4, n)
}

pub fn lifted(m: &mut M, s: T) -> T {
    let x = var(m, 0);
    let rest = after(m, s, 1);
    cons(m, x, rest)
}

/// The text under `n` more variables.
pub fn up(m: &mut M, t: T, n: usize) -> T {
    let s = shift(m, n);
    knot::subst(m, none(), t, s)
}

fn image_at_end(m: &mut M, s: T, i: usize) -> T {
    let a = kid(s, 0);
    if aux(s) == 0 {
        var(m, i + aux(a) as usize)
    } else if aux(s) == 1 && i == 0 {
        a
    } else if aux(s) == 3 && i < len(a) {
        kid(a, i)
    } else if aux(s) == 4 && i < aux(a) as usize {
        var(m, aux(a) as usize - 1 - i)
    } else {
        assert!(aux(s) >= 3);
        mk0(m, NIL, 0)
    }
}

/// `σ i`.
pub fn image(m: &mut M, mut s: T, mut i: usize) -> T {
    advice::tick(&mut m.adv, i as u64 / 8);
    let mut n = 0;
    loop {
        if aux(s) == 2 {
            n += aux(kid(s, 0)) as usize;
        } else if aux(s) == 1 && i > 0 {
            i -= 1;
        } else {
            break;
        }
        s = kid(s, 1);
    }
    let t = image_at_end(m, s, i);
    if n == 0 { t } else { up(m, t, n) }
}

/// Appends the kids of `t` from `from` up to `to`, with the substitution made.
fn push_substs(m: &mut M, out: &mut Vec<T>, lv: T, t: T, s: T, from: usize, to: usize) {
    let mut i = from;
    while i < to {
        out.push(knot::subst(m, lv, kid(t, i), s));
        i += 1;
    }
}

/// The kids of a binder that are not under its variable.
fn outside(k: u8) -> usize {
    if k == PI || k == LAMP {
        1
    } else if k == LET {
        2
    } else {
        0
    }
}

fn subst_node(m: &mut M, lv: T, t: T, s: T) -> T {
    let k = tag(t);
    let mut kids = buffer(m);
    if k >= BINDERS {
        let n = outside(k);
        assert!(n <= len(t));
        push_substs(m, &mut kids, lv, t, s, 0, n);
        let inner = lifted(m, s);
        push_substs(m, &mut kids, lv, t, inner, n, len(t));
    } else if k >= LEVELED {
        kids.push(level::put_in(m, lv, kid(t, 0)));
        push_substs(m, &mut kids, lv, t, s, 1, len(t));
    } else if k >= STATIC {
        kids.push(kid(t, 0));
        push_substs(m, &mut kids, lv, t, s, 1, len(t));
    } else {
        assert!(k > LEVEL);
        push_substs(m, &mut kids, lv, t, s, 0, len(t));
    }
    finish(m, k, aux(t), kids)
}

/// A text with no closure and no free variable, at the levels `lv` (or none), with the substitution made.
pub fn subst(m: &mut M, lv: T, t: T, s: T) -> T {
    if tag(t) == BVAR {
        return image(m, s, aux(t) as usize);
    }
    if closed(t) && (is_none(lv) || !has_params(t)) {
        return t;
    }
    let known = get(&m.memo, MEMO_SUBST, lv, t, s, none());
    if !is_none(known) {
        return known;
    }
    advice::tick(&mut m.adv, len(t) as u64);
    assert!(closed(lv));
    let r = subst_node(m, lv, t, s);
    put(&mut m.memo, MEMO_SUBST, lv, t, s, none(), r);
    r
}

/// The same of each text of a LIST.
pub fn substs(m: &mut M, lv: T, ts: T, s: T) -> T {
    let mut out = buffer(m);
    push_substs(m, &mut out, lv, ts, s, 0, len(ts));
    finish(m, LIST, 0, out)
}

pub fn ups(m: &mut M, ts: T, n: usize) -> T {
    let s = shift(m, n);
    substs(m, none(), ts, s)
}

/// `n` variables in a row, the outermost first, the last with the index `below`.
pub fn vars(m: &mut M, mut n: usize, below: usize) -> T {
    advice::tick(&mut m.adv, n as u64);
    let mut out = buffer(m);
    while n > 0 {
        n -= 1;
        out.push(var(m, below + n));
    }
    finish(m, LIST, 0, out)
}

/// The first `n` entries of a tuple.
pub fn untuple(m: &mut M, n: usize, t: T) -> T {
    let mut out = buffer(m);
    let mut i = 0;
    while i < n {
        out.push(mk1(m, PROJ, i as u64, t));
        i += 1;
    }
    finish(m, LIST, 0, out)
}

/// `conss vs σ`.
pub fn conss(m: &mut M, vs: T, mut s: T) -> T {
    let mut i = 0;
    while i < len(vs) {
        s = cons(m, kid(vs, i), s);
        i += 1;
    }
    s
}

/// `Subst.env vs`.
pub fn env_of(m: &mut M, vs: T) -> T {
    let s = nth_var(m, 0);
    conss(m, vs, s)
}

/// The node with the kids of `t` from `from` up to `to`.
pub fn slice(m: &mut M, k: u8, a: u64, t: T, from: usize, to: usize) -> T {
    let mut kids = buffer(m);
    push_kids(&mut kids, t, from, to);
    finish(m, k, a, kids)
}

pub fn tuple(m: &mut M, xs: T) -> T {
    slice(m, TUPLE, 0, xs, 0, len(xs))
}

pub fn apps(m: &mut M, f: T, xs: T) -> T {
    if len(xs) == 0 {
        return f;
    }
    let mut kids = buffer(m);
    kids.push(f);
    push_kids(&mut kids, xs, 0, len(xs));
    finish(m, APP, 0, kids)
}

pub fn eapps(m: &mut M, mut e: T, rs: T) -> T {
    let mut i = 0;
    while i < len(rs) {
        e = mk2(m, EAPP, (len(rs) - 1 - i) as u64, e, kid(rs, i));
        i += 1;
    }
    e
}

/// `k x₀ (k x₁ … last)`, for PI or CONS.
pub fn chain(m: &mut M, k: u8, xs: T, mut last: T) -> T {
    advice::tick(&mut m.adv, len(xs) as u64);
    let mut i = len(xs);
    while i > 0 {
        i -= 1;
        last = mk2(m, k, 0, kid(xs, i), last);
    }
    last
}

pub fn tuple_type(m: &mut M, tele: T) -> T {
    let nil = mk0(m, NIL, 0);
    let t = chain(m, PI, tele, nil);
    mk1(m, TUPLETY, len(tele) as u64, t)
}

/// `substTele`.
pub fn subst_tele(m: &mut M, lv: T, tele: T, mut s: T) -> T {
    let mut out = buffer(m);
    let mut i = 0;
    while i < len(tele) {
        out.push(knot::subst(m, lv, kid(tele, i), s));
        s = lifted(m, s);
        i += 1;
    }
    finish(m, LIST, 0, out)
}
