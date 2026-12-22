// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stack of arguments, and the eliminator at a point constructor.
use crate::prelude::*;
use crate::{decl, globals};

#[inline(always)]
pub fn pop(s: &mut Vec<T>) -> T {
    let n = s.len() - 1;
    let v = s[n];
    s.truncate(n);
    v
}

#[inline(always)]
pub fn replace(s: &mut Vec<T>, at: usize, v: T) {
    s[at] = v;
}

/// Pushes the kids of `v` from `from` on, so that the first is on top.
#[inline(always)]
pub fn push_back(s: &mut Vec<T>, v: T, from: usize) {
    let mut i = len(v);
    while i > from {
        i -= 1;
        s.push(kid(v, i));
    }
}

/// Appends the first `n` arguments.
#[inline(always)]
pub fn push_top(out: &mut Vec<T>, s: &Vec<T>, n: usize) {
    let mut i = 0;
    while i < n {
        i += 1;
        out.push(s[s.len() - i]);
    }
}

/// The APP or CASES of `f` at the first `n` arguments.
pub fn spine(m: &mut M, k: u8, f: T, s: &Vec<T>, n: usize) -> T {
    let mut kids = buffer(m);
    kids.push(f);
    push_top(&mut kids, s, n);
    finish(m, k, 0, kids)
}

fn place(labels: T, label: u64) -> usize {
    let mut k = 0;
    while aux(kid(labels, k)) != label {
        k += 1;
    }
    k
}

/// The field of a record that is written out, else the projection.
#[inline(always)]
pub fn project(m: &mut M, r: T, label: u64) -> (T, bool) {
    if tag(r) == REC {
        (kid(r, 1 + place(kid(r, 0), label)), false)
    } else if tag(r) == TUPLE {
        (kid(r, label as usize), false)
    } else {
        (mk1(m, PROJ, label, r), true)
    }
}

/// The node with `p` for its kid `at`.
pub fn with_kid(m: &mut M, v: T, at: usize, p: T) -> T {
    if same(kid(v, at), p) {
        return v;
    }
    let mut kids = buffer(m);
    push_kids(&mut kids, v, 0, at);
    kids.push(p);
    push_kids(&mut kids, v, at + 1, len(v));
    finish(m, tag(v), aux(v), kids)
}

/// The rule of the recursive field `j` at the parameters, the fields and the eliminator of its sort.
fn hypothesis(m: &mut M, d: T, c: T, cases: T, con: T, j: usize) -> T {
    let all = expose(m, cases);
    let elim = kid(all, 0);
    assert!(
        tag(all) == CASES && tag(elim) == ELIM && !is_none(kid(elim, 0)) && len(kid(elim, 0)) > 0
    );
    let other = aux(elim) / PAIR * PAIR + (aux(decl::field(c, j)) - 1);
    assert!(aux(decl::field(c, j)) <= PAIR);
    let f = if other == aux(elim) {
        cases
    } else {
        let mut kids = buffer(m);
        kids.push(mk1(m, ELIM, other, kid(elim, 0)));
        push_kids(&mut kids, all, 1, len(all));
        finish(m, CASES, 0, kids)
    };
    let mut vals = buffer(m);
    push_kids(&mut vals, all, 1, 1 + decl::np(d));
    push_kids(&mut vals, con, 0, len(con));
    vals.push(f);
    let e = Env {
        vals,
        base: none(),
        lv: kid(elim, 0),
    };
    let r = later(m, &e, decl::hypothesis(c, j));
    leave(m, e);
    r
}

/// Pushes the fields, each recursive one over its hypothesis.
#[inline(always)]
fn push_fields(m: &mut M, d: T, c: T, cases: T, con: T, s: &mut Vec<T>) {
    let mut j = len(con);
    while j > 0 {
        j -= 1;
        let field = decl::field(c, j);
        if aux(field) != 0 {
            let own = aux(field) == aux(c) + 1 && decl::is_simple(field);
            let h = if own {
                mk2(m, APP, 0, cases, kid(con, j))
            } else {
                hypothesis(m, d, c, cases, con, j)
            };
            s.push(h);
        }
        s.push(kid(con, j));
    }
}

/// The body of a method whose λs take the fields and name no hypothesis.
#[inline(always)]
fn bind_fields(e: &mut Env, mut t: T, c: T, con: T) -> T {
    let mut j = 0;
    while j < len(con) {
        assert!(tag(t) == LAM);
        bind(e, kid(con, j));
        t = kid(t, 0);
        if aux(decl::field(c, j)) != 0 {
            assert!(tag(t) == LAM && mask(kid(t, 0)) & 1 == 0);
            bind(e, none());
            t = kid(t, 0);
        }
        j += 1;
    }
    t
}

/// The declaration of a CASES text.
#[inline(always)]
pub fn declaration(g: &G, t: T) -> T {
    assert!(tag(kid(t, 0)) == ELIM);
    globals::find(g, DATA, aux(kid(t, 0)) / PAIR)
}

#[inline(always)]
pub fn indices(g: &G, t: T) -> usize {
    decl::ni(declaration(g, t), (aux(kid(t, 0)) % PAIR) as usize)
}

/// The CASES text `t`, whose value is `cases` if that has been made, at its indices and the constructor `con`: the text that goes on.
#[inline(always)]
pub fn iota(m: &mut M, g: &G, e: &mut Env, t: T, cases: T, con: T, s: &mut Vec<T>) -> T {
    let (d, at) = (declaration(g, t), (aux(con) % PAIR) as usize);
    advice::eval::iota(&mut m.adv, con);
    let c = decl::con(d, at);
    assert!(tag(con) == CON && aux(kid(t, 0)) == aux(con) / PAIR * PAIR + aux(c));
    assert!(len(t) == 1 + decl::ne(d) && len(con) == decl::nf(c));
    assert!(!is_none(d) && len(kid(kid(t, 0), 0)) as u64 == decl::levels(d) + 1 && aux(c) < PAIR);
    s.truncate(s.len() - 1 - decl::ni(d, decl::sort(c)));
    let method = kid(t, len(t) - decl::nc(d) + at);
    if advice::eval::in_place(method, c) {
        return bind_fields(e, method, c, con);
    }
    let f = if is_none(cases) {
        later(m, e, t)
    } else {
        cases
    };
    push_fields(m, d, c, f, con, s);
    method
}
