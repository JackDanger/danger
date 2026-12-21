// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state of a task, and short ways to make nodes.
use crate::advice::Advice;
use crate::prelude::*;
use store::{Heap, Memo, give, mk, mk_marked, take};

pub struct M {
    pub h: Heap,
    pub memo: Memo,
    pub adv: Advice,
}

#[inline(always)]
pub fn is_none(t: T) -> bool {
    tag(t) == NONE
}

#[inline(always)]
pub fn node(m: &mut M, tag: u8, aux: u64, kids: &[T]) -> T {
    mk(&mut m.h, tag, aux, kids)
}

#[inline(always)]
pub fn mk0(m: &mut M, tag: u8, aux: u64) -> T {
    let kids: [T; 0] = [];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk1(m: &mut M, tag: u8, aux: u64, a: T) -> T {
    let kids: [T; 1] = [a];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk2(m: &mut M, tag: u8, aux: u64, a: T, b: T) -> T {
    let kids: [T; 2] = [a, b];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk3(m: &mut M, tag: u8, aux: u64, a: T, b: T, c: T) -> T {
    let kids: [T; 3] = [a, b, c];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk4(m: &mut M, tag: u8, aux: u64, a: T, b: T, c: T, d: T) -> T {
    let kids: [T; 4] = [a, b, c, d];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk5(m: &mut M, tag: u8, aux: u64, a: T, b: T, c: T, d: T, e: T) -> T {
    let kids: [T; 5] = [a, b, c, d, e];
    mk(&mut m.h, tag, aux, &kids)
}

#[inline(always)]
pub fn mk6(m: &mut M, tag: u8, aux: u64, a: T, b: T, c: T, d: T, e: T, f: T) -> T {
    let kids: [T; 6] = [a, b, c, d, e, f];
    mk(&mut m.h, tag, aux, &kids)
}

/// An empty vector from the pool.
#[inline(always)]
pub fn buffer(m: &mut M) -> Vec<T> {
    take(&mut m.h)
}

#[inline(always)]
pub fn release(m: &mut M, v: Vec<T>) {
    give(&mut m.h, v)
}

/// The node with these kids. The vector goes back to the pool.
#[inline(always)]
pub fn finish(m: &mut M, tag: u8, aux: u64, kids: Vec<T>) -> T {
    let t = mk(&mut m.h, tag, aux, &kids);
    give(&mut m.h, kids);
    t
}

/// Appends the kids of `t` from `from` up to `to`.
#[inline(always)]
pub fn push_kids(out: &mut Vec<T>, t: T, from: usize, to: usize) {
    let mut i = from;
    while i < to {
        out.push(kid(t, i));
        i += 1;
    }
}

/// A name above `n` and above every name in `t`.
#[inline(always)]
pub fn above(n: u64, t: T) -> u64 {
    let k = top(t);
    if k > n { k } else { n }
}

/// The free variable of this name and type. One of 𝕀 or 𝔽 is marked.
pub fn fvar(m: &mut M, name: u64, ty: T) -> T {
    let kids = [ty];
    mk_marked(
        &mut m.h,
        crate::advice::variable_marks(ty),
        FVAR,
        name,
        &kids,
    )
}

/// `f a`, with nothing computed; an application grows in place of nesting.
pub fn app(m: &mut M, f: T, a: T) -> T {
    if tag(f) != APP || len(f) == 0 {
        return mk2(m, APP, 0, f, a);
    }
    let mut kids = buffer(m);
    push_kids(&mut kids, f, 0, len(f));
    kids.push(a);
    finish(m, APP, 0, kids)
}

#[inline(always)]
pub fn want(ok: bool, kind: u8) {
    if !ok {
        no!(kind)
    }
}
