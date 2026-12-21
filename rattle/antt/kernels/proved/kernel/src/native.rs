// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Literals, and the operations on them. bind.rs has checked that each bound definition computes its operation.
use crate::numeral::*;
use crate::prelude::*;
use crate::{chars, data, globals};

/// NAT, BIG, CHAR or STR.
#[inline(always)]
pub fn is_literal(v: T) -> bool {
    tag(v) == NAT || tag(v) == BIG || tag(v) == CHAR || tag(v) == STR
}

/// The aux of the first constructor of an extension's sort, which is bound.
#[inline(always)]
pub fn first(g: &G, ext: u64) -> u64 {
    let row = globals::find(g, NAT, ext);
    want(!is_none(row), INVALID_LITERAL);
    aux(row) * PAIR
}

fn peel_numeral(m: &mut M, g: &G, v: T) -> T {
    if is_below(m, v, 1) {
        return mk0(m, CON, first(g, EXT_NAT));
    }
    let less = with_word(m, OP_SUB, v, 1);
    mk1(m, CON, first(g, EXT_NAT) + 1, less)
}

pub fn unit(m: &mut M) -> T {
    let labels = mk0(m, LIST, 0);
    mk1(m, REC, 0, labels)
}

/// The CON that a literal is.
pub fn peel(m: &mut M, g: &G, v: T) -> T {
    if is_numeral(v) {
        return peel_numeral(m, g, v);
    }
    if tag(v) == CHAR {
        let n = mk0(m, NAT, aux(v));
        let proof = unit(m);
        return mk2(m, CON, first(g, EXT_CHAR), n, proof);
    }
    assert!(tag(v) == STR);
    let list = kid(v, 0);
    if aux(v) >= len(list) as u64 {
        return mk0(m, CON, first(g, EXT_STRING));
    }
    let c = mk0(m, CHAR, aux(kid(list, aux(v) as usize)));
    let rest = mk1(m, STR, aux(v) + 1, list);
    mk2(m, CON, first(g, EXT_STRING) + 1, c, rest)
}

/// The aux of the CON that a CON or a literal is, whose fields are pushed.
#[inline(always)]
pub fn take_apart(m: &mut M, g: &G, v: T, out: &mut Vec<T>) -> u64 {
    if tag(v) == NAT && aux(v) > 0 {
        out.push(mk0(m, NAT, aux(v) - 1));
        return first(g, EXT_NAT) + 1;
    }
    let con = if tag(v) == CON { v } else { peel(m, g, v) };
    assert!(tag(con) == CON);
    push_kids(out, con, 0, len(con));
    aux(con)
}

/// The NAT that a CON is, if it is `zero`, or `suc` of a NAT; else the CON.
#[inline(always)]
pub fn fold(m: &mut M, g: &G, v: T) -> T {
    let row = globals::find(g, NAT, EXT_NAT);
    if is_none(row) || tag(v) != CON {
        v
    } else if aux(v) == aux(row) * PAIR && len(v) == 0 {
        mk0(m, NAT, 0)
    } else if aux(v) == aux(row) * PAIR + 1 && len(v) == 1 && tag(kid(v, 0)) == NAT {
        with_word(m, OP_ADD, kid(v, 0), 1)
    } else {
        v
    }
}

/// The CON with this aux and one field; a numeral if it is `suc` of one.
#[inline(always)]
pub fn successor(m: &mut M, g: &G, con: u64, v: T) -> T {
    if is_numeral(v) && con == first(g, EXT_NAT) + 1 {
        with_word(m, OP_ADD, v, 1)
    } else {
        mk1(m, CON, con, v)
    }
}

fn equal_from(a: T, mut i: usize, b: T, mut j: usize) -> bool {
    while i < len(a) {
        if j >= len(b) || aux(kid(a, i)) != aux(kid(b, j)) {
            return false;
        }
        i += 1;
        j += 1;
    }
    j >= len(b)
}

/// Two literals.
pub fn equal(a: T, b: T) -> bool {
    if tag(a) != tag(b) {
        return false;
    }
    match tag(a) {
        NAT | CHAR => aux(a) == aux(b),
        BIG => equal_from(kid(a, 0), 0, kid(b, 0), 0),
        STR => equal_from(kid(a, 0), aux(a) as usize, kid(b, 0), aux(b) as usize),
        _ => false,
    }
}

fn scalars(v: T) -> Vec<u64> {
    let mut s = Vec::new();
    push_numbers(&mut s, kid(v, 0), aux(v) as usize);
    chars::all_scalar(&s);
    s
}

fn string(m: &mut M, s: &Vec<u64>) -> T {
    let list = list_of(m, s);
    mk1(m, STR, 0, list)
}

fn sort(m: &mut M, g: &G, ext: u64) -> T {
    advice::native::met(&mut m.adv, ext);
    let levels = mk0(m, LIST, 0);
    mk1(m, DATA, first(g, ext), levels)
}

/// The type of a literal that is written, which is checked.
#[expect(unused_variables)]
pub fn infer(m: &mut M, g: &G, cx: T, v: T) -> T {
    if is_numeral(v) {
        sort(m, g, EXT_NAT)
    } else if tag(v) == CHAR {
        want(chars::is_scalar(aux(v)), INVALID_LITERAL);
        sort(m, g, EXT_CHAR)
    } else {
        assert!(tag(v) == STR);
        scalars(v);
        sort(m, g, EXT_STRING)
    }
}

/// The head form, or the numeral that it was found to be.
fn recall(m: &mut M, g: &G, cx: T, v: T) -> T {
    let v = knot::whnf(m, g, cx, v);
    let known = store::get(&m.memo, MEMO_NUMERAL, cx, v, none(), none());
    if is_none(known) { v } else { known }
}

/// Down a run of `suc`, which are pushed: the numeral at its end, or none.
fn descend(m: &mut M, g: &G, cx: T, mut v: T, sucs: &mut Vec<T>) -> T {
    let zero = first(g, EXT_NAT);
    loop {
        v = recall(m, g, cx, v);
        if is_numeral(v) {
            return v;
        }
        if tag(v) != CON || advice::tick(&mut m.adv, 1) {
            return none();
        }
        if aux(v) == zero && len(v) == 0 {
            return mk0(m, NAT, 0);
        }
        if aux(v) != zero + 1 || len(v) != 1 {
            return none();
        }
        sucs.push(v);
        v = kid(v, 0);
    }
}

/// Up again. Some of a long run are remembered, so that it is not gone through twice.
fn ascend(m: &mut M, cx: T, sucs: &Vec<T>, mut n: T) -> T {
    let mut i = sucs.len();
    while i > 0 {
        i -= 1;
        n = with_word(m, OP_ADD, n, 1);
        let link = sucs[i];
        if i % 16 == 4 {
            store::put(&mut m.memo, MEMO_NUMERAL, cx, link, none(), none(), n);
        }
    }
    n
}

/// The numeral that a value computes to, or none.
fn as_numeral(m: &mut M, g: &G, cx: T, v: T) -> T {
    let v = knot::whnf(m, g, cx, v);
    if is_numeral(v) {
        return v;
    }
    if tag(v) != CON {
        return none();
    }
    let mut sucs = buffer(m);
    let end = descend(m, g, cx, v, &mut sucs);
    let n = if is_none(end) {
        end
    } else {
        ascend(m, cx, &sucs, end)
    };
    release(m, sucs);
    n
}

/// Its type is seen to be a record type with no field.
fn has_no_field(m: &mut M, g: &G, cx: T, p: T) -> bool {
    let ty = knot::type_of(m, g, cx, p);
    if is_none(ty) {
        return false;
    }
    let ty = knot::whnf(m, g, cx, ty);
    let ty = data::record_type(m, g, cx, ty);
    tag(ty) == RECTY && len(kid(ty, 0)) == 0
}

/// It is the record with no field.
fn is_unit(m: &mut M, g: &G, cx: T, p: T) -> bool {
    let p = knot::whnf(m, g, cx, p);
    if tag(p) == REC {
        len(p) == 1 && len(kid(p, 0)) == 0
    } else {
        has_no_field(m, g, cx, p)
    }
}

/// The CHAR that a value computes to, or none.
fn as_char(m: &mut M, g: &G, cx: T, v: T) -> T {
    let v = knot::whnf(m, g, cx, v);
    if tag(v) == CHAR {
        return v;
    }
    if tag(v) != CON || aux(v) != first(g, EXT_CHAR) || len(v) != 2 {
        return none();
    }
    let n = as_numeral(m, g, cx, kid(v, 0));
    if tag(n) == NAT && chars::is_scalar(aux(n)) && is_unit(m, g, cx, kid(v, 1)) {
        mk0(m, CHAR, aux(n))
    } else {
        none()
    }
}

fn gather(m: &mut M, g: &G, cx: T, mut v: T, s: &mut Vec<u64>) -> bool {
    let nil = first(g, EXT_STRING);
    loop {
        v = knot::whnf(m, g, cx, v);
        if tag(v) == STR {
            push_numbers(s, kid(v, 0), aux(v) as usize);
            return true;
        }
        if tag(v) != CON || advice::tick(&mut m.adv, 1) {
            return false;
        }
        if aux(v) != nil + 1 || len(v) != 2 {
            return aux(v) == nil && len(v) == 0;
        }
        let c = as_char(m, g, cx, kid(v, 0));
        if is_none(c) {
            return false;
        }
        s.push(aux(c));
        v = kid(v, 1);
    }
}

/// Whether a value computes to a text, and its scalar values.
fn as_text(m: &mut M, g: &G, cx: T, v: T) -> (bool, Vec<u64>) {
    let mut s = Vec::new();
    let found = gather(m, g, cx, v, &mut s);
    chars::all_scalar(&s);
    advice::tick(&mut m.adv, s.len() as u64 / 16);
    (found, s)
}

/// What is bound to a constant: 0, or the operation plus 32 times the id of the type of orderings.
#[inline(always)]
pub fn binding(g: &G, c: T) -> u64 {
    if tag(c) != DEF {
        return 0;
    }
    let row = globals::find(g, APP, aux(c));
    if is_none(row) || len(kid(c, 0)) != 0 {
        0
    } else {
        aux(row)
    }
}

/// How many arguments the DEF takes as an operation; 0 if it is none.
#[inline(always)]
pub fn arity(g: &G, c: T) -> usize {
    advice::native::arity(binding(g, c))
}

#[inline(always)]
fn at_numerals(m: &mut M, bound: u64, x: T, y: T) -> T {
    let op = (bound % 32) as u8;
    let n = arith(m, op, x, y);
    if op != OP_COMPARE {
        return n;
    }
    assert!(tag(n) == NAT);
    mk0(m, CON, bound / 32 * PAIR + aux(n))
}

/// The answer of `c x y`, if `c` is an operation, the two are numerals, and it costs next to nothing; else none.
#[inline]
pub fn at_sight(m: &mut M, g: &G, c: T, x: T, y: T) -> T {
    if !is_numeral(x) || !is_numeral(y) {
        return none();
    }
    let bound = binding(g, c);
    if bound % 32 == 0 || bound % 32 >= 15 || !advice::native::at_sight(&mut m.adv, c, bound, x, y)
    {
        return none();
    }
    at_numerals(m, bound, x, y)
}

fn on_numerals(m: &mut M, g: &G, cx: T, bound: u64, call: T) -> T {
    let x = as_numeral(m, g, cx, kid(call, 1));
    if is_none(x) {
        return x;
    }
    if bound % 32 == 15 {
        assert!(len(call) == 2);
        return with_word(m, OP_LOG2, x, 0);
    }
    assert!(len(call) == 3);
    let y = as_numeral(m, g, cx, kid(call, 2));
    if is_none(y) || !advice::native::affords(&mut m.adv, bound, x, y) {
        return none();
    }
    at_numerals(m, bound, x, y)
}

fn on_char(m: &mut M, g: &G, cx: T, call: T) -> T {
    assert!(len(call) == 2);
    let c = as_char(m, g, cx, kid(call, 1));
    if is_none(c) {
        return c;
    }
    assert!(chars::is_scalar(aux(c)));
    mk0(m, NAT, chars::width(aux(c)))
}

fn on_two_texts(m: &mut M, g: &G, cx: T, bound: u64, call: T, mut s: Vec<u64>) -> T {
    assert!(len(call) == 3);
    let (found, t) = as_text(m, g, cx, kid(call, 2));
    if !found {
        return none();
    }
    match (bound % 32) as u8 {
        OP_APPEND => {
            chars::append(&mut s, &t);
            string(m, &s)
        }
        OP_ORDER => mk0(m, CON, bound / 32 * PAIR + chars::compare(&s, &t)),
        OP_FIND => {
            advice::native::search(&mut m.adv, &s, &t);
            mk0(m, NAT, chars::find(&s, &t))
        }
        _ => panic!(),
    }
}

fn char_at(m: &mut M, g: &G, cx: T, call: T, s: &Vec<u64>) -> T {
    assert!(len(call) == 3);
    let a = as_numeral(m, g, cx, kid(call, 2));
    if is_none(a) {
        return a;
    }
    let c = chars::char_at(m, s, a);
    mk0(m, CHAR, c)
}

fn slice(m: &mut M, g: &G, cx: T, call: T, s: &Vec<u64>) -> T {
    assert!(len(call) == 4);
    let a = as_numeral(m, g, cx, kid(call, 2));
    if is_none(a) {
        return a;
    }
    let b = as_numeral(m, g, cx, kid(call, 3));
    if is_none(b) {
        return b;
    }
    let t = chars::slice(m, s, a, b);
    string(m, &t)
}

fn all_ascii(list: T) -> bool {
    let mut i = 0;
    while i < len(list) {
        if aux(kid(list, i)) >= 128 {
            return false;
        }
        i += 1;
    }
    true
}

fn is_ascii(m: &mut M, list: T) -> bool {
    if !is_none(store::get(
        &m.memo,
        MEMO_ASCII,
        none(),
        list,
        none(),
        none(),
    )) {
        return true;
    }
    let yes = all_ascii(list);
    if yes {
        store::put(&mut m.memo, MEMO_ASCII, none(), list, none(), none(), list);
    }
    yes
}

/// The characters of a STR from the one at `i` up to the one at `to`.
fn window(v: T, mut i: u64, to: u64) -> Vec<u64> {
    let mut s = Vec::new();
    while i < to && i < len(kid(v, 0)) as u64 - aux(v) {
        s.push(aux(kid(kid(v, 0), (aux(v) + i) as usize)));
        i += 1;
    }
    s
}

/// `char_at` or `slice` of a literal in ASCII, which is not read from its start; else none.
fn on_ascii(m: &mut M, g: &G, cx: T, bound: u64, call: T) -> T {
    if bound % 32 < 21 || bound % 32 > 22 {
        return none();
    }
    let v = knot::whnf(m, g, cx, kid(call, 1));
    if tag(v) != STR || !is_ascii(m, kid(v, 0)) {
        return none();
    }
    let a = as_numeral(m, g, cx, kid(call, 2));
    if tag(a) != NAT || aux(a) >= len(kid(v, 0)) as u64 - aux(v) {
        return none();
    }
    if bound % 32 == 21 {
        assert!(len(call) == 3);
        return mk0(m, CHAR, aux(kid(kid(v, 0), (aux(v) + aux(a)) as usize)));
    }
    assert!(len(call) == 4);
    let b = as_numeral(m, g, cx, kid(call, 3));
    if tag(b) != NAT {
        return none();
    }
    let s = window(v, aux(a), aux(b));
    advice::tick(&mut m.adv, s.len() as u64 / 16);
    string(m, &s)
}

fn on_text(m: &mut M, g: &G, cx: T, bound: u64, call: T) -> T {
    let (found, s) = as_text(m, g, cx, kid(call, 1));
    if !found {
        return none();
    }
    match (bound % 32) as u8 {
        OP_LEN => {
            assert!(len(call) == 2);
            mk0(m, NAT, chars::bytes(&s))
        }
        OP_COUNT => {
            assert!(len(call) == 2);
            mk0(m, NAT, s.len() as u64)
        }
        OP_CHAR_AT => char_at(m, g, cx, call, &s),
        OP_SLICE => slice(m, g, cx, call, &s),
        _ => on_two_texts(m, g, cx, bound, call, s),
    }
}

/// The answer of an operation at just its arguments (one flat APP), which are forced; or none.
pub fn operate(m: &mut M, g: &G, cx: T, call: T) -> T {
    assert!(tag(call) == APP);
    let bound = binding(g, kid(call, 0));
    assert!(bound % 32 != 0);
    let answer = if bound % 32 < 16 {
        on_numerals(m, g, cx, bound, call)
    } else if bound % 32 == 16 {
        on_char(m, g, cx, call)
    } else {
        let r = on_ascii(m, g, cx, bound, call);
        if is_none(r) {
            on_text(m, g, cx, bound, call)
        } else {
            r
        }
    };
    advice::native::answered(&mut m.adv, kid(call, 0), answer);
    answer
}
