// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bindings are checked: the item has to satisfy laws.rs, with every seal open.
use crate::prelude::*;
use crate::{check, cof, data, globals, laws, level, native};

/// The item that is to be bound, as a constant, and the sorts that it leads to; `n` stands in for one that it does not.
pub struct Site {
    pub cx: T,
    pub root: T,
    pub op: u64,
    pub n: T,
    pub o: T,
    pub c: T,
    pub t: T,
}

/// A part of a text, or of the item that it names; or none.
fn next_to(m: &mut M, g: &G, cx: T, t: T, k: usize) -> T {
    if tag(t) == DEF {
        if k == 0 {
            globals::type_text(m, g, t)
        } else {
            globals::body_text(m, g, cx, t)
        }
    } else if tag(t) == DATA {
        assert!(closed(t) && aux(t) % PAIR == 0 && k < 2);
        data::con_type(m, g, t, aux(t) + k as u64)
    } else {
        assert!(
            tag(t) != FVAR && (tag(t) < STATIC || tag(t) >= BINDERS) && (k == 0 || !is_closure(t))
        );
        kid(t, k)
    }
}

/// Texts that the item leads to. Whatever table has the item has all that they name.
fn explore(m: &mut M, g: &G, cx: T, root: T) -> Vec<T> {
    let mut near = Vec::new();
    near.push(root);
    while advice::native::explores(&mut m.adv, g, &near) {
        let t = next_to(
            m,
            g,
            cx,
            near[advice::native::source(&m.adv)],
            advice::native::way(&m.adv),
        );
        assert!(!is_none(t));
        near.push(t);
    }
    near
}

fn pick(m: &mut M, g: &G, near: &Vec<T>, ch: u8) -> T {
    let t = near[advice::native::pick(&m.adv, g, near, ch)];
    assert!(closed(t) && top(t) == 0);
    t
}

fn pick_sort(m: &mut M, g: &G, near: &Vec<T>, ch: u8) -> T {
    let t = pick(m, g, near, ch);
    want(
        tag(t) == DATA && aux(t) % PAIR == 0 && len(kid(t, 0)) == 0,
        INVALID_SIGNATURE,
    );
    t
}

fn sort_at(m: &mut M, s: &Site, k: u64) -> T {
    match k {
        1 => s.n,
        2 => s.o,
        3 => s.c,
        4 => s.t,
        5 => level::zero(m),
        6 => mk2(m, PI, 0, s.n, s.n),
        7 => {
            let rest = mk2(m, PI, 0, s.n, s.n);
            mk2(m, PI, 0, s.n, rest)
        }
        _ => panic!(),
    }
}

fn type_at(m: &mut M, s: &Site, code: u64) -> T {
    let a = sort_at(m, s, code % 10);
    if code < 10 {
        return a;
    }
    let b = type_at(m, s, code / 10);
    mk2(m, PI, 0, a, b)
}

fn two_fields(m: &mut M, con: u64) -> T {
    let a = mk0(m, BVAR, 1);
    let b = mk0(m, BVAR, 0);
    mk2(m, CON, con, a, b)
}

fn two_lams(m: &mut M, body: T) -> T {
    let inner = mk1(m, LAM, 0, body);
    mk1(m, LAM, 0, inner)
}

fn constructor(m: &mut M, s: &Site, code: u64, k: u64) -> T {
    match code {
        1 => mk0(m, CON, aux(s.n)),
        2 => mk0(m, CON, aux(s.o) + k),
        4 => mk0(m, CON, aux(s.t)),
        11 => {
            let x = mk0(m, BVAR, 0);
            let body = mk1(m, CON, aux(s.n) + 1, x);
            mk1(m, LAM, 0, body)
        }
        443 => {
            let body = two_fields(m, aux(s.t) + 1);
            two_lams(m, body)
        }
        _ => panic!(),
    }
}

fn earlier(m: &mut M, g: &G, s: &Site, near: &Vec<T>, ch: u8, op: u64) -> T {
    let c = pick(m, g, near, ch);
    let bound = native::binding(g, c);
    want(bound % 32 == op, INVALID_SIGNATURE);
    if op == 6 || op == 20 {
        want(bound / 32 * PAIR == aux(s.o), INVALID_SIGNATURE);
    }
    c
}

fn equal(m: &mut M, g: &G, cx: T, ty: T, a: T, b: T) {
    let ty = at_levels(m, none(), ty);
    let a = at_levels(m, none(), a);
    let b = at_levels(m, none(), b);
    want(knot::conv(m, g, cx, ty, a, b), INVALID_SIGNATURE);
}

fn itself(m: &mut M, g: &G, s: &Site, ty: T) -> T {
    let own = knot::type_of(m, g, s.cx, s.root);
    assert!(!is_none(own));
    want(knot::conv_ty(m, g, s.cx, own, ty), INVALID_SIGNATURE);
    s.root
}

/// What a letter stands for, which has the letter's type.
fn meaning(m: &mut M, g: &G, s: &Site, near: &Vec<T>, ch: u8) -> T {
    let (kind, code, n) = laws::letter(ch);
    let ty = type_at(m, s, code);
    check::is_type(m, g, s.cx, ty);
    let t = match kind {
        0 => return fvar(m, ch as u64, ty),
        1 => mk0(m, NAT, n),
        2 => constructor(m, s, code, n),
        3 => {
            if n == s.op {
                itself(m, g, s, ty)
            } else {
                earlier(m, g, s, near, ch, n)
            }
        }
        4 => pick(m, g, near, ch),
        5 => {
            assert!(aux(s.c) == native::first(g, EXT_CHAR));
            mk0(m, CHAR, 0)
        }
        _ => panic!(),
    };
    check::definition(m, g, s.cx, ty, t);
    t
}

/// A LIST of what each letter stands for, or none.
#[expect(unused_variables)]
fn meanings(m: &mut M, g: &G, s: &Site, near: &Vec<T>, ext: u64) -> T {
    let mut all = buffer(m);
    let mut ch = 0u8;
    while ch < 128 {
        let t = if advice::native::is_used(&m.adv, ch) {
            meaning(m, g, s, near, ch)
        } else {
            none()
        };
        all.push(t);
        ch += 1;
    }
    finish(m, LIST, 0, all)
}

fn applied(m: &mut M, f: T, a: T) -> T {
    if is_none(f) { a } else { mk2(m, APP, 0, f, a) }
}

fn known(all: T, ch: u8) -> T {
    let t = kid(all, ch as usize);
    assert!(!is_none(t));
    t
}

/// One more letter of the laws. `now` is the term that is being read, and `outer` a CONS list of those around it.
fn read(m: &mut M, g: &G, s: &Site, all: T, ch: u8, now: T, outer: T) -> (T, T) {
    if ch == b' ' {
        (now, outer)
    } else if ch == b'(' || ch == b'=' {
        (none(), mk2(m, CONS, 0, now, outer))
    } else if ch == b')' {
        (applied(m, kid(outer, 0), now), kid(outer, 1))
    } else if laws::sort(ch) != 0 {
        let ty = sort_at(m, s, laws::sort(ch));
        equal(m, g, s.cx, ty, kid(outer, 0), now);
        (none(), none())
    } else {
        (applied(m, now, known(all, ch)), outer)
    }
}

fn obeys(m: &mut M, g: &G, s: &Site, all: T, text: &Vec<u8>) {
    let mut now = none();
    let mut outer = none();
    let mut i = 0;
    while i < text.len() {
        let (a, b) = read(m, g, s, all, text[i], now, outer);
        now = a;
        outer = b;
        i += 1;
    }
}

/// `(n : N) → P n → result`
fn over_fields(m: &mut M, s: &Site, all: T, result: T) -> T {
    let n = mk0(m, BVAR, 0);
    let proof = mk2(m, APP, 0, known(all, b'P'), n);
    let rest = mk2(m, PI, 0, proof, result);
    mk2(m, PI, 0, s.n, rest)
}

/// `k` is the first field of a character.
fn code(m: &mut M, g: &G, s: &Site, all: T) {
    let ty = over_fields(m, s, all, s.n);
    let c = two_fields(m, aux(s.c));
    let left = mk2(m, APP, 0, known(all, b'k'), c);
    let left = two_lams(m, left);
    let right = mk0(m, BVAR, 1);
    let right = two_lams(m, right);
    check::is_type(m, g, s.cx, ty);
    check::definition(m, g, s.cx, ty, left);
    check::definition(m, g, s.cx, ty, right);
    equal(m, g, s.cx, ty, left, right);
}

/// A character is a number with an element of `P`, and the empty record is an element of `u`.
fn characters(m: &mut M, g: &G, s: &Site, all: T) {
    let unit = native::unit(m);
    check::definition(m, g, s.cx, known(all, b'u'), unit);
    let ty = over_fields(m, s, all, s.c);
    let c = two_fields(m, aux(s.c));
    let c = two_lams(m, c);
    check::definition(m, g, s.cx, ty, c);
    if !is_none(kid(all, 107)) {
        code(m, g, s, all);
    }
}

/// The sort of extension `x` is `found`, if that matters to `ext`, whose own is `own`.
fn is_sort(g: &G, x: u64, ext: u64, own: u64, found: T) {
    if x < ext {
        want(aux(found) == native::first(g, x), INVALID_SIGNATURE);
    } else if x == ext {
        want(aux(found) == own, INVALID_SIGNATURE);
    }
}

/// Checks the laws. The answer is the id of the type of orderings.
fn lawful(m: &mut M, g: &G, ext: u64, own: u64, op: u8, root: T) -> u64 {
    advice::native::begin_binding(&mut m.adv, g, ext, own, op, root);
    let cx = cof::unsealed(m);
    let near = explore(m, g, cx, root);
    let n = pick_sort(m, g, &near, b'N');
    let o = pick_sort(m, g, &near, b'O');
    let c = pick_sort(m, g, &near, b'C');
    let t = pick_sort(m, g, &near, b'T');
    is_sort(g, EXT_NAT, ext, own, n);
    is_sort(g, EXT_CHAR, ext, own, c);
    is_sort(g, EXT_STRING, ext, own, t);
    let s = Site {
        cx,
        root,
        op: op as u64,
        n,
        o,
        c,
        t,
    };
    let all = meanings(m, g, &s, &near, ext);
    obeys(m, g, &s, all, &laws::of_sort(ext));
    obeys(m, g, &s, all, &laws::of_operation(op));
    if ext != EXT_NAT {
        characters(m, g, &s, all);
    }
    aux(o) / PAIR
}

/// Part 6, as a task. After it a NAT of aux `id` may stand under (NAT, ext).
pub fn sort(m: &mut M, g: &G, ext: u64, id: u64) -> u64 {
    let levels = mk0(m, LIST, 0);
    let root = mk1(m, DATA, id * PAIR, levels);
    let cx = cof::unsealed(m);
    check::is_type(m, g, cx, root);
    lawful(m, g, ext, id * PAIR, 0, root);
    id
}

/// Part 7, as a task. After it a NAT whose aux is the answer may stand under (APP, id).
pub fn op(m: &mut M, g: &G, ext: u64, k: u64, id: u64) -> u64 {
    let op = advice::native::operation(g, ext, k);
    assert!(0 < op && op < 24 && ext == crate::numeral::order(op as u64, 16));
    let levels = mk0(m, LIST, 0);
    let root = mk1(m, DEF, id, levels);
    lawful(m, g, ext, native::first(g, ext), op, root) * 32 + op as u64
}
