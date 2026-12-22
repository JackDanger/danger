// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines: a value in which a fresh dimension occurs, made a function of it. And other trees that are built with loose variables.
use crate::prelude::*;
use store::{get, put};

/// The tree that these words spell, kids first: each has a tag, an aux and the number of kids, a byte for each.
pub fn build(m: &mut M, code: &[u32]) -> T {
    let mut stack = Vec::new();
    let mut i = 0;
    while i < code.len() {
        let w = code[i];
        let from = stack.len() - (w % 256) as usize;
        let kids = tail(m, &stack, from);
        stack.truncate(from);
        stack.push(finish(m, (w / 65536) as u8, (w / 256 % 256) as u64, kids));
        i += 1;
    }
    stack[0]
}

/// The entries from `i` on.
#[inline(always)]
pub fn tail(m: &mut M, all: &[T], mut i: usize) -> Vec<T> {
    let mut out = buffer(m);
    while i < all.len() {
        out.push(all[i]);
        i += 1;
    }
    out
}

#[inline(always)]
pub fn bvar(m: &mut M, i: usize) -> T {
    mk0(m, BVAR, i as u64)
}

#[inline(always)]
pub fn dim_lam(m: &mut M, body: T) -> T {
    mk1(m, LAM, DIMT as u64, body)
}

#[inline(always)]
pub fn applied(m: &mut M, f: T, a: T) -> T {
    mk2(m, APP, 0, f, a)
}

/// The dimension of this name.
#[inline(always)]
pub fn dimension(m: &mut M, z: u64) -> T {
    let ty = mk0(m, DIMT, 0);
    fvar(m, z, ty)
}

/// The text `t` at these levels, with `vals` for its variables, the last at index 0. They need not be closed.
pub fn substituted(m: &mut M, t: T, lv: T, vals: Vec<T>) -> T {
    let mut kids = buffer(m);
    kids.push(t);
    kids.push(lv);
    let mut i = vals.len();
    while i > 0 {
        i -= 1;
        kids.push(vals[i]);
    }
    release(m, vals);
    finish(m, WCLO, 0, kids)
}

#[inline(always)]
fn binds(k: u8, j: usize) -> usize {
    let first = if k == PI || k == LAMP {
        1
    } else if k == LET {
        2
    } else {
        0
    };
    if k >= BINDERS && j >= first { 1 } else { 0 }
}

/// How many kids at the front are no terms of the node's own scope.
#[inline(always)]
fn fixed(v: T) -> usize {
    if tag(v) == WCLO && aux(v) != 0 {
        3
    } else if is_closure(v) {
        2
    } else if tag(v) >= STATIC && tag(v) < BINDERS {
        1
    } else {
        0
    }
}

fn abstract_kids(m: &mut M, z: u64, k: usize, v: T) -> T {
    let (mut kids, from) = (buffer(m), fixed(v));
    let mut j = 0;
    while j < len(v) {
        let x = kid(v, j);
        if top(x) <= z {
            kids.push(x);
        } else {
            assert!(j >= from);
            kids.push(knot::abstracted(m, z, k + binds(tag(v), j), x));
        }
        j += 1;
    }
    finish(m, tag(v), aux(v), kids)
}

/// Of a closure in whose text the dimension occurs: the text gets one more variable.
fn abstract_text(m: &mut M, z: u64, k: usize, v: T) -> T {
    let e = Env {
        vals: Vec::new(),
        base: v,
        lv: kid(v, 1),
    };
    let (mut kids, n) = (buffer(m), loose(kid(v, 0)));
    assert!(top(e.lv) <= z && closed(e.lv));
    kids.push(knot::abstracted(m, z, n, kid(v, 0)));
    kids.push(e.lv);
    let mut i = 0;
    while i < n {
        kids.push(knot::abstracted(m, z, k, lookup(&e, i)));
        i += 1;
    }
    kids.push(bvar(m, k));
    finish(m, WCLO, 0, kids)
}

/// `v` with the index `k` for the name `z`, which is the greatest in it.
pub fn abstracted(m: &mut M, z: u64, k: usize, v: T) -> T {
    if top(v) <= z {
        return v;
    }
    let index = bvar(m, k);
    if tag(v) == FVAR {
        assert!(aux(v) == z);
        return index;
    }
    assert!(tag(v) != BVAR);
    if !is_closure(v) && weight(v) <= 24 {
        return abstract_kids(m, z, k, v);
    }
    let name = mk0(m, NAT, z);
    let known = get(&m.memo, MEMO_ABSTRACT, name, v, index, none());
    if !is_none(known) {
        return known;
    }
    advice::tick(&mut m.adv, 1);
    let w = if is_closure(v) && top(kid(v, 0)) > z {
        abstract_text(m, z, k, v)
    } else {
        abstract_kids(m, z, k, v)
    };
    put(&mut m.memo, MEMO_ABSTRACT, name, v, index, none(), w);
    w
}

/// `λ z. v`.
pub fn line(m: &mut M, z: u64, v: T) -> T {
    let body = abstracted(m, z, 0, v);
    let it = dim_lam(m, body);
    assert!(closed(it));
    it
}
