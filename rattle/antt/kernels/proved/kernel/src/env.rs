// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Texts in environments. Nothing here computes: each result denotes the very term that its input does.
//!
//! A value is a closed tree. Any value is a text in an environment (`text`, `enter`); a closure holds the values of just the
//! loose variables of its text, so that equal instances are one word.
use crate::level;
use crate::prelude::*;
use store::{get, listed, listed_at, put};

/// Index 0 is the last of `vals`; the indices past them are those of the closure `base`. `lv`: the levels, or none.
pub struct Env {
    pub vals: Vec<T>,
    pub base: T,
    pub lv: T,
}

#[inline(always)]
pub fn is_closure(v: T) -> bool {
    tag(v) == CLO || tag(v) == WCLO
}

#[inline(always)]
pub fn empty(m: &mut M, lv: T) -> Env {
    Env {
        vals: buffer(m),
        base: none(),
        lv,
    }
}

#[inline(always)]
pub fn enter(m: &mut M, v: T) -> Env {
    if is_closure(v) {
        Env {
            vals: buffer(m),
            base: v,
            lv: kid(v, 1),
        }
    } else {
        empty(m, none())
    }
}

#[inline(always)]
pub fn text(v: T) -> T {
    if is_closure(v) { kid(v, 0) } else { v }
}

/// The tag of the value's text.
#[inline(always)]
pub fn former(v: T) -> u8 {
    tag(text(v))
}

#[inline(always)]
pub fn leave(m: &mut M, e: Env) {
    release(m, e.vals)
}

#[inline(always)]
pub fn bind(e: &mut Env, v: T) {
    e.vals.push(v)
}

#[cold]
#[inline(never)]
fn captured_wide(c: T, i: usize) -> T {
    if aux(c) == 0 {
        return if 2 + i < len(c) {
            kid(c, 2 + i)
        } else {
            none()
        };
    }
    let at = kid(c, 2);
    let mut k = 0;
    while k < len(at) {
        if aux(kid(at, k)) == i as u64 {
            return kid(c, 3 + k);
        }
        k += 1;
    }
    none()
}

#[inline(always)]
pub fn captured(c: T, i: usize) -> T {
    if tag(c) == CLO {
        if i < 64 && (aux(c) >> i) & 1 == 1 {
            kid(c, 2 + (aux(c) & ((1u64 << i) - 1)).count_ones() as usize)
        } else {
            none()
        }
    } else if tag(c) == WCLO {
        captured_wide(c, i)
    } else {
        none()
    }
}

#[inline(always)]
pub fn lookup(e: &Env, i: usize) -> T {
    let n = e.vals.len();
    if i < n {
        e.vals[n - 1 - i]
    } else {
        captured(e.base, i - n)
    }
}

#[inline(always)]
fn levels_for(e: &Env, t: T) -> T {
    if has_params(t) { e.lv } else { none() }
}

fn indices(m: &mut M, t: T) -> T {
    let mut at = buffer(m);
    let mut k = 0;
    while k < listed(t) {
        at.push(mk0(m, NAT, listed_at(t, k) as u64));
        k += 1;
    }
    finish(m, LIST, 0, at)
}

#[inline(never)]
fn close_wide(m: &mut M, e: &Env, t: T, mut kids: Vec<T>) -> T {
    advice::wide_closure(&mut m.adv, t);
    let mut k = 0;
    if listed(t) == 0 {
        while k < loose(t) {
            kids.push(lookup(e, k));
            k += 1;
        }
        finish(m, WCLO, 0, kids)
    } else {
        let at = indices(m, t);
        kids.push(at);
        while k < len(at) {
            kids.push(lookup(e, aux(kid(at, k)) as usize));
            k += 1;
        }
        finish(m, WCLO, 1, kids)
    }
}

/// The closure of a text.
#[inline(never)]
pub fn close(m: &mut M, e: &Env, t: T) -> T {
    let mut kids = buffer(m);
    kids.push(t);
    kids.push(levels_for(e, t));
    if loose(t) > 64 {
        return close_wide(m, e, t, kids);
    }
    let mut rest = mask(t);
    while rest != 0 {
        kids.push(lookup(e, rest.trailing_zeros() as usize));
        rest &= rest - 1;
    }
    finish(m, CLO, mask(t), kids)
}

/// Appends the values of the kids of `t` from `from` up to `to`.
#[inline(always)]
pub fn push_later(m: &mut M, out: &mut Vec<T>, e: &Env, t: T, from: usize, to: usize) {
    let mut i = from;
    while i < to {
        out.push(later(m, e, kid(t, i)));
        i += 1;
    }
}

#[inline(never)]
fn layer1(m: &mut M, e: &Env, t: T) -> T {
    let a = later(m, e, kid(t, 0));
    mk1(m, tag(t), aux(t), a)
}

#[inline(never)]
fn layer2(m: &mut M, e: &Env, t: T) -> T {
    let (a, b) = (later(m, e, kid(t, 0)), later(m, e, kid(t, 1)));
    mk2(m, tag(t), aux(t), a, b)
}

#[inline(never)]
fn layer3(m: &mut M, e: &Env, t: T) -> T {
    let (a, b, c) = (
        later(m, e, kid(t, 0)),
        later(m, e, kid(t, 1)),
        later(m, e, kid(t, 2)),
    );
    mk3(m, tag(t), aux(t), a, b, c)
}

#[inline(never)]
fn layer4(m: &mut M, e: &Env, t: T) -> T {
    let (a, b, c, d) = (
        later(m, e, kid(t, 0)),
        later(m, e, kid(t, 1)),
        later(m, e, kid(t, 2)),
        later(m, e, kid(t, 3)),
    );
    mk4(m, tag(t), aux(t), a, b, c, d)
}

/// The value of a text that is no variable and binds none, with the text's own tag.
#[inline(always)]
pub fn layer(m: &mut M, e: &Env, t: T) -> T {
    if tag(t) <= WCLO || tag(t) >= STATIC {
        return any_layer(m, e, t);
    }
    let n = len(t);
    if n == 1 {
        layer1(m, e, t)
    } else if n == 2 {
        layer2(m, e, t)
    } else if n == 3 {
        layer3(m, e, t)
    } else if n == 4 {
        layer4(m, e, t)
    } else {
        any_layer(m, e, t)
    }
}

#[inline(never)]
fn any_layer(m: &mut M, e: &Env, t: T) -> T {
    let k = tag(t);
    assert!(k != BVAR && k < BINDERS);
    if k == FVAR {
        assert!(closed(t));
        return t;
    }
    let mut kids = buffer(m);
    if is_closure(t) {
        kids.push(kid(t, 0));
        kids.push(if is_none(kid(t, 1)) {
            levels_for(e, kid(t, 0))
        } else {
            level::put_in(m, e.lv, kid(t, 1))
        });
        if k == WCLO && aux(t) != 0 {
            assert!(closed(kid(t, 2)));
            kids.push(kid(t, 2));
        }
    } else if k >= LEVELED {
        kids.push(level::put_in(m, e.lv, kid(t, 0)));
    } else if k >= STATIC {
        assert!(closed(kid(t, 0)));
        kids.push(kid(t, 0));
    }
    let from = kids.len();
    push_later(m, &mut kids, e, t, from, len(t));
    finish(m, k, aux(t), kids)
}

#[inline(always)]
fn make(m: &mut M, e: &Env, t: T) -> T {
    if tag(t) >= BINDERS || advice::put_off(t) {
        close(m, e, t)
    } else {
        layer(m, e, t)
    }
}

/// `later`, of what is no variable.
#[inline(never)]
pub fn value(m: &mut M, e: &Env, t: T) -> T {
    if !closed(t) {
        return make(m, e, t);
    }
    let lv = levels_for(e, t);
    if is_none(lv) && advice::stays(t) {
        return t;
    }
    let known = get(&m.memo, MEMO_CLOSED, lv, t, none(), none());
    if !is_none(known) {
        return known;
    }
    closed_value(m, lv, t)
}

#[inline(never)]
fn closed_value(m: &mut M, lv: T, t: T) -> T {
    let bare = Env {
        vals: Vec::new(),
        base: none(),
        lv,
    };
    let v = make(m, &bare, t);
    put(&mut m.memo, MEMO_CLOSED, lv, t, none(), none(), v);
    v
}

/// The value of a text: a small one is built, a large one is a closure.
#[inline(always)]
pub fn later(m: &mut M, e: &Env, t: T) -> T {
    if tag(t) == BVAR {
        lookup(e, aux(t) as usize)
    } else {
        knot::env_value(m, e, t)
    }
}

/// The value of a closed text at these levels.
pub fn at_levels(m: &mut M, lv: T, t: T) -> T {
    let bare = Env {
        vals: Vec::new(),
        base: none(),
        lv,
    };
    later(m, &bare, t)
}

/// The same value as a node of its own former; only a binder may stay a closure.
pub fn expose(m: &mut M, mut v: T) -> T {
    while is_closure(v) && former(v) < BINDERS {
        let e = Env {
            vals: Vec::new(),
            base: v,
            lv: kid(v, 1),
        };
        v = if former(v) == BVAR {
            later(m, &e, text(v))
        } else {
            layer(m, &e, text(v))
        };
    }
    v
}

/// Kid `i` of a binder, which is not under its variable.
pub fn part(m: &mut M, v: T, i: usize) -> T {
    let e = enter(m, v);
    let r = later(m, &e, kid(text(v), i));
    leave(m, e);
    r
}

/// Kid `i` of a binder, at a value for its variable.
pub fn inst(m: &mut M, v: T, i: usize, a: T) -> T {
    let mut e = enter(m, v);
    bind(&mut e, a);
    let r = later(m, &e, kid(text(v), i));
    leave(m, e);
    r
}
