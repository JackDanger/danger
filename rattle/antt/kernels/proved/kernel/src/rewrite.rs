// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! States of code: values in which a free variable stands for the register of its number. What has none is a constant.
use crate::advice::code as how;
use crate::prelude::*;

/// `forced` is noted in place of a type, for advice.
pub fn register(m: &mut M, k: usize, forced: bool) -> T {
    let note = mk0(m, NAT, how::note(forced));
    mk1(m, FVAR, k as u64, note)
}

/// Appends the registers from `k` up to `to`.
pub fn push_registers(m: &mut M, out: &mut Vec<T>, mut k: usize, to: usize) {
    while k < to {
        out.push(register(m, k, false));
        k += 1;
    }
}

/// How many kids at the front of a node that binds nothing are no values.
#[inline(always)]
pub fn fixed(t: T) -> usize {
    assert!(tag(t) > FVAR && tag(t) < BINDERS);
    if tag(t) == WCLO && aux(t) != 0 {
        3
    } else if is_closure(t) {
        2
    } else if tag(t) >= STATIC {
        1
    } else {
        0
    }
}

/// The other kids are terms, each of which may be reduced in its place.
pub fn is_plain(k: u8) -> bool {
    (k >= PRF && k <= THE) || (k >= TUPLE && k <= HCOM) || k == CON || k == REC
}

fn all_shaped(m: &mut M, t: T) -> bool {
    let mut i = 0;
    while i < len(t) {
        if !knot::shaped(m, kid(t, i)) {
            return false;
        }
        i += 1;
    }
    true
}

fn shaped_telescope(m: &mut M, mut t: T) -> bool {
    while tag(t) == PI {
        if !knot::shaped(m, kid(t, 0)) {
            return false;
        }
        t = kid(t, 1);
    }
    tag(t) == NIL
}

fn shaped_node(m: &mut M, t: T) -> bool {
    if tag(t) == RECTY {
        shaped_telescope(m, kid(t, 1))
    } else if tag(t) == TUPLETY {
        shaped_telescope(m, kid(t, 0))
    } else if tag(t) == EXT {
        aux(t) == 0 && loose(kid(t, 1)) <= 1 && all_shaped(m, t)
    } else {
        (is_plain(tag(t)) || is_closure(t) || tag(t) >= BINDERS) && all_shaped(m, t)
    }
}

/// The text's variables stand where terms do, so that their values may be reduced in their places.
pub fn shaped(m: &mut M, t: T) -> bool {
    if closed(t)
        || tag(t) == BVAR
        || !is_none(store::get(&m.memo, MEMO_SHAPED, none(), t, none(), none()))
    {
        return true;
    }
    let yes = shaped_node(m, t);
    if yes {
        store::put(&mut m.memo, MEMO_SHAPED, none(), t, none(), none(), t);
    } else {
        how::found_unshaped(&mut m.adv, t);
    }
    yes
}

/// What the rules put for `t`; or none.
#[inline(always)]
pub fn ruled(rules: &Vec<(T, T)>, t: T) -> T {
    let at = how::rule_for(rules, t);
    if at >= rules.len() {
        return none();
    }
    let (from, to) = rules[at];
    assert!(same(from, t));
    to
}

#[inline(always)]
pub fn add_rule(rules: &mut Vec<(T, T)>, from: T, to: T) {
    rules.push((from, to))
}

fn rewrite_kids(m: &mut M, rules: &Vec<(T, T)>, done: &mut Vec<(T, T)>, t: T) -> T {
    let (mut kids, mut i) = (buffer(m), fixed(t));
    push_kids(&mut kids, t, 0, i);
    while i < len(t) {
        kids.push(knot::rewrite(m, rules, done, kid(t, i)));
        i += 1;
    }
    if how::unchanged(t, &kids) {
        release(m, kids);
        t
    } else {
        finish(m, tag(t), aux(t), kids)
    }
}

fn rewrite_below(m: &mut M, rules: &Vec<(T, T)>, done: &mut Vec<(T, T)>, t: T) -> T {
    if top(t) != 0 && (is_plain(tag(t)) || is_closure(t) && knot::shaped(m, kid(t, 0))) {
        rewrite_kids(m, rules, done, t)
    } else {
        t
    }
}

/// The state with the rules applied wherever they may be.
pub fn rewrite(m: &mut M, rules: &Vec<(T, T)>, done: &mut Vec<(T, T)>, t: T) -> T {
    if how::is_untouched(&m.adv, t) {
        return t;
    }
    let known = ruled(done, t);
    if !is_none(known) {
        return known;
    }
    let next = ruled(rules, t);
    let r = rewrite_below(m, rules, done, if is_none(next) { t } else { next });
    add_rule(done, t, r);
    r
}

pub fn rewritten(m: &mut M, rules: &Vec<(T, T)>, t: T) -> T {
    let mut done = Vec::new();
    how::begin_rewrite(&mut m.adv, rules);
    knot::rewrite(m, rules, &mut done, t)
}

pub fn replaced(m: &mut M, t: T, from: T, to: T) -> T {
    let mut rules = Vec::new();
    add_rule(&mut rules, from, to);
    rewritten(m, &rules, t)
}

fn text_of_kids(m: &mut M, held: &Vec<T>, done: &mut Vec<(T, T)>, t: T) -> T {
    let (mut kids, mut i) = (buffer(m), fixed(t));
    push_kids(&mut kids, t, 0, i);
    while i < len(t) {
        kids.push(knot::text_of(m, held, done, kid(t, i)));
        i += 1;
    }
    finish(m, tag(t), aux(t), kids)
}

/// The state as a text, whose variables have the values `held`.
pub fn text_of(m: &mut M, held: &Vec<T>, done: &mut Vec<(T, T)>, t: T) -> T {
    if top(t) == 0 {
        return t;
    }
    if tag(t) == FVAR {
        let at = how::place_of(held, t);
        assert!(same(held[at], t));
        return mk0(m, BVAR, at as u64);
    }
    let known = ruled(done, t);
    if !is_none(known) {
        return known;
    }
    let r = text_of_kids(m, held, done, t);
    add_rule(done, t, r);
    r
}

fn gather_kids(m: &mut M, held: &mut Vec<T>, t: T) {
    let mut i = fixed(t);
    while i < len(t) {
        knot::gather(m, held, kid(t, i));
        i += 1;
    }
}

/// Appends the registers of a state.
pub fn gather(m: &mut M, held: &mut Vec<T>, t: T) {
    if how::is_new(&mut m.adv, t) {
        if tag(t) == FVAR {
            held.push(t)
        } else {
            gather_kids(m, held, t)
        }
    }
}

#[inline(always)]
pub fn push_all(out: &mut Vec<T>, more: &Vec<T>) {
    let mut i = 0;
    while i < more.len() {
        out.push(more[i]);
        i += 1;
    }
}

/// The state as one closure over its registers.
pub fn outlined(m: &mut M, t: T) -> T {
    let (mut held, mut done) = (Vec::new(), Vec::new());
    how::begin_walk(&mut m.adv);
    knot::gather(m, &mut held, t);
    let mut kids = buffer(m);
    kids.push(knot::text_of(m, &held, &mut done, t));
    kids.push(none());
    push_all(&mut kids, &held);
    finish(m, WCLO, 0, kids)
}
