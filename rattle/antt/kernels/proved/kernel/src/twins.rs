// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two values that spell one term, found with no node made: their closures may be cut in other places.
use crate::level;
use crate::prelude::*;

/// A text inside the value `of`, under so many of its binders.
pub struct Place {
    pub of: T,
    pub text: T,
    pub under: usize,
}

#[inline(always)]
fn start(v: T) -> Place {
    Place {
        of: v,
        text: text(v),
        under: 0,
    }
}

/// Kid `i`, which is under `more` binders more; or the value that it stands for.
#[inline(always)]
fn down(p: &Place, i: usize, more: usize) -> Place {
    let (t, under) = (kid(p.text, i), p.under + more);
    if tag(t) == BVAR && aux(t) as usize >= under {
        start(captured(p.of, aux(t) as usize - under))
    } else if under == 0 && !is_closure(p.of) {
        start(t)
    } else {
        Place {
            of: p.of,
            text: t,
            under,
        }
    }
}

#[inline(always)]
fn levels(v: T) -> T {
    if is_closure(v) { kid(v, 1) } else { none() }
}

#[inline(always)]
fn at_sight(p: &Place, q: &Place) -> bool {
    if !same(p.text, q.text) {
        false
    } else if closed(p.text) {
        !has_params(p.text) || same(levels(p.of), levels(q.of))
    } else if tag(p.text) == BVAR {
        (aux(p.text) as usize) < p.under && (aux(p.text) as usize) < q.under
    } else {
        same(p.of, q.of) && p.under == q.under
    }
}

/// The kids from `i` on; those from `bound` on are under a binder.
#[inline(always)]
fn kids(m: &mut M, p: &Place, q: &Place, mut i: usize, bound: usize) -> bool {
    while i < len(p.text) {
        let more = if i < bound { 0 } else { 1 };
        let (x, y) = (down(p, i, more), down(q, i, more));
        if !at_sight(&x, &y) && !knot::twin_nodes(m, &x, &y) {
            return false;
        }
        i += 1;
    }
    true
}

#[inline(always)]
fn fronts(m: &mut M, p: &Place, q: &Place) -> bool {
    if tag(p.text) < LEVELED {
        return same(kid(p.text, 0), kid(q.text, 0));
    }
    let a = level::put_in(m, levels(p.of), kid(p.text, 0));
    same(a, level::put_in(m, levels(q.of), kid(q.text, 0)))
}

#[inline(always)]
fn one_former(a: T, b: T) -> bool {
    tag(a) == tag(b) && tag(a) > WCLO && aux(a) == aux(b) && len(a) == len(b)
}

pub fn nodes(m: &mut M, p: &Place, q: &Place) -> bool {
    let k = tag(p.text);
    if !one_former(p.text, q.text) || advice::conv::tired(&mut m.adv) {
        false
    } else if k >= BINDERS {
        kids(
            m,
            p,
            q,
            0,
            if k == PI || k == LAMP {
                1
            } else if k == LET {
                2
            } else {
                0
            },
        )
    } else if k >= STATIC {
        fronts(m, p, q) && kids(m, p, q, 1, len(p.text))
    } else {
        kids(m, p, q, 0, len(p.text))
    }
}

#[inline(always)]
pub fn values(m: &mut M, a: T, b: T) -> bool {
    advice::conv::may_be_twins(&mut m.adv, a) && knot::twin_nodes(m, &start(a), &start(b))
}
