// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code for a state (rewrite.rs). The state is reduced as far as it goes with its registers unknown. A part that advice picks
//! becomes an instruction, and the register for its result takes its place. So on, up to the end or to cases.
//!
//! An instruction is a LIST whose aux is its kind plus 16 times the number of registers before it:
//! [part, next instruction, note], or from DO_RETURN on [state, none, note]; DO_SWITCH has [scrutinee, state, note, cases, NAT place].
use crate::advice::code as how;
use crate::iota::*;
use crate::native;
use crate::prelude::*;
use crate::rewrite::*;

fn push_texts(m: &mut M, e: &Env, t: T, s: &mut Vec<T>) {
    let mut i = len(t);
    while i > 1 {
        i -= 1;
        s.push(later(m, e, kid(t, i)));
    }
}

/// β and lets, until the head is a value.
fn unwind(m: &mut M, e: &mut Env, mut t: T, s: &mut Vec<T>) -> T {
    loop {
        let k = tag(t);
        if (k == LAM || k == LAMP) && s.len() > 0 {
            bind(e, pop(s));
            t = kid(t, (k - LAM) as usize);
        } else if k == LET {
            let x = later(m, e, kid(t, 1));
            bind(e, x);
            t = kid(t, 2);
        } else if k == THE {
            t = kid(t, 1);
        } else if k == APP && !closed(t) {
            push_texts(m, e, t, s);
            return later(m, e, kid(t, 0));
        } else if how::layered(t) {
            return layer(m, e, t);
        } else {
            return later(m, e, t);
        }
    }
}

fn unwind_value(m: &mut M, f: T, s: &mut Vec<T>) -> T {
    let mut e = enter(m, f);
    let r = unwind(m, &mut e, text(f), s);
    leave(m, e);
    r
}

fn simple_argument(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, s: &mut Vec<T>, at: usize) {
    let v = knot::simple(m, g, cx, rules, s[at]);
    replace(s, at, v);
}

fn select(m: &mut M, g: &G, f: T, s: &mut Vec<T>) -> T {
    let at = s.len() - 1 - indices(g, text(f));
    if top(s[at]) == 0 && native::is_literal(s[at]) {
        let con = native::peel(m, g, s[at]);
        assert!(top(con) == 0);
        replace(s, at, con);
    }
    assert!(former(f) == CASES);
    let mut e = enter(m, f);
    let t = iota(m, g, &mut e, text(f), f, s[at], s);
    let r = unwind(m, &mut e, t, s);
    leave(m, e);
    r
}

/// One move of the head `f` at its arguments.
fn turn(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, what: usize, f: T, s: &mut Vec<T>) -> T {
    let (k, n) = ((what % 8) as u8, what / 8);
    if k == TURN_HEAD {
        knot::simple(m, g, cx, rules, f)
    } else if k == TURN_ENTER {
        unwind_value(m, f, s)
    } else if k == TURN_ARGUMENT {
        simple_argument(m, g, cx, rules, s, n);
        f
    } else if k == TURN_SELECT {
        select(m, g, f, s)
    } else if k == TURN_CALL {
        let part = spine(m, APP, f, s, n);
        s.truncate(s.len() - n);
        part
    } else if tag(f) == APP {
        push_back(s, f, 1);
        kid(f, 0)
    } else {
        assert!(tag(f) == PROJ);
        let r = knot::simple(m, g, cx, rules, kid(f, 0));
        project(m, r, aux(f)).0
    }
}

fn turns(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, mut f: T, s: &mut Vec<T>) -> T {
    let mut what = how::first_turn(f);
    while what != 0 {
        let next = turn(m, g, cx, rules, what, f, s);
        what = how::next_turn(&mut m.adv, g, cx, what, f, next, s);
        f = next;
    }
    f
}

pub fn applied(m: &mut M, f: T, s: &Vec<T>) -> T {
    if s.len() == 0 {
        f
    } else {
        spine(m, APP, f, s, s.len())
    }
}

/// What the state comes to, which is added to the rules.
pub fn simple(m: &mut M, g: &G, cx: T, rules: &mut Vec<(T, T)>, v: T) -> T {
    if top(v) == 0 {
        let r = knot::whnf(m, g, cx, v);
        assert!(top(r) == 0);
        return r;
    }
    let known = ruled(rules, v);
    if !is_none(known) {
        return known;
    }
    let mut s = buffer(m);
    let f = turns(m, g, cx, rules, v, &mut s);
    let r = applied(m, f, &s);
    release(m, s);
    add_rule(rules, v, r);
    if !same(r, v) {
        add_rule(rules, r, r);
    }
    r
}

/// All who share a part get what it came to.
fn settled(m: &mut M, g: &G, cx: T, state: T) -> T {
    if !how::may_move(&mut m.adv) {
        return state;
    }
    let mut rules = Vec::new();
    let r = knot::simple(m, g, cx, &mut rules, state);
    rewritten(m, &rules, r)
}

fn picked(m: &mut M, mut t: T) -> T {
    while how::goes_down(&mut m.adv) {
        t = kid(t, how::way(&mut m.adv));
    }
    t
}

/// The state with `p` for kid `at` of the application `part`.
pub fn placed(m: &mut M, state: T, part: T, at: usize, p: T) -> T {
    assert!(tag(part) == APP);
    let to = with_kid(m, part, at, p);
    replaced(m, state, part, to)
}

fn operand(m: &mut M, kind: u8, part: T) -> T {
    if how::is_outlined(kind) {
        outlined(m, part)
    } else {
        part
    }
}

fn note(m: &mut M, kind: u8, part: T) -> T {
    let n = how::noted(&mut m.adv, kind, part);
    mk0(m, NAT, n)
}

/// A block of code, for a state with `n` registers.
pub fn block(m: &mut M, g: &G, cx: T, from: T, n: usize) -> T {
    let state = settled(m, g, cx, from);
    let kind = how::plan(&mut m.adv, g, cx, state);
    assert!(kind < 16);
    let (part, head) = (picked(m, state), n as u64 * 16 + kind as u64);
    let at = how::way(&mut m.adv);
    if kind == DO_SWITCH {
        let (said, place) = (note(m, kind, part), mk0(m, NAT, at as u64));
        return mk5(m, LIST, head, kid(part, at), state, said, part, place);
    }
    if kind >= DO_RETURN {
        let x = operand(m, kind, state);
        let said = note(m, kind, x);
        return mk3(m, LIST, head, x, none(), said);
    }
    let r = register(m, n, how::forces(kind, part, at));
    let (x, rest) = if kind == DO_COPY {
        (kid(part, at), placed(m, state, part, at, r))
    } else {
        (operand(m, kind, part), replaced(m, state, part, r))
    };
    let said = note(m, kind, x);
    let next = knot::block(m, g, cx, rest, n + 1);
    mk3(m, LIST, head, x, next, said)
}
