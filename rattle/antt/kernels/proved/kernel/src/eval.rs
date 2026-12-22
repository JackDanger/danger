// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluation. In a trial that is cut short, any of these may stop early.
//!
//! The machine is a text in an environment, or a value, at a stack of arguments (the first on top). If it is `eager` it goes to the
//! head form; else it unfolds no definition, hypothesis or Kan operation. A `true` beside a result says that it is at its end.
use crate::advice::eval as how;
use crate::iota::*;
use crate::prelude::*;
use crate::{code, cof, cube, globals, kan, native};
use store::{cell, set_cell};

// Cells.

#[inline(always)]
fn cell_kind(eager: bool) -> u8 {
    if eager { MEMO_WHNF } else { MEMO_OPEN }
}

/// What the value is known to come to, or none.
#[inline(always)]
fn at_hand(m: &M, cx: T, eager: bool, v: T) -> T {
    if how::inert(v) {
        v
    } else {
        cell(&m.memo, cell_kind(eager), cof::narrow(cx, marks(v)), v)
    }
}

#[inline(always)]
fn normal(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> T {
    let r = at_hand(m, cx, eager, v);
    if is_none(r) {
        knot::eval_force(m, g, cof::narrow(cx, marks(v)), eager, v)
    } else {
        r
    }
}

/// As far as it goes with no definition, hypothesis or Kan operation unfolded.
#[inline(always)]
pub fn opened(m: &mut M, g: &G, cx: T, v: T) -> T {
    normal(m, g, cx, false, v)
}

/// The head form.
#[inline(always)]
pub fn whnf(m: &mut M, g: &G, cx: T, v: T) -> T {
    normal(m, g, cx, true, v)
}

/// The head form if it has been computed, else none.
#[inline(always)]
pub fn known(m: &M, cx: T, v: T) -> T {
    at_hand(m, cx, true, v)
}

fn hand_out(m: &mut M, cx: T, eager: bool, waiting: &Vec<T>, r: T) {
    let mut k = 0;
    while k < waiting.len() {
        set_cell(&mut m.memo, cell_kind(eager), cx, waiting[k], r);
        k += 1;
    }
}

/// The value is at its end.
#[inline(always)]
fn rests(m: &mut M, cx: T, eager: bool, v: T) {
    if !how::inert(v) && !advice::cut(&m.adv) {
        set_cell(
            &mut m.memo,
            cell_kind(eager),
            cof::narrow(cx, marks(v)),
            v,
            v,
        );
    }
}

#[inline(always)]
fn chase(m: &mut M, g: &G, cx: T, eager: bool, waiting: &mut Vec<T>, mut v: T) -> T {
    loop {
        if advice::tick(&mut m.adv, 1) {
            return v;
        }
        waiting.push(v);
        let (r, end) = reduce(m, g, cx, eager, v);
        if end {
            rests(m, cx, eager, r);
            return r;
        }
        let known = at_hand(m, cx, eager, r);
        if !is_none(known) {
            return known;
        }
        if !same(cof::narrow(cx, marks(r)), cx) {
            return normal(m, g, cx, eager, r);
        }
        v = r;
    }
}

/// Goes on to the end, and gives that to all that was passed on the way.
pub fn force(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> T {
    let mut waiting = buffer(m);
    let r = chase(m, g, cx, eager, &mut waiting, v);
    if !advice::cut(&m.adv) {
        hand_out(m, cx, eager, &waiting, r);
    }
    release(m, waiting);
    r
}

// Texts.

/// An application of a variable or a constant, for which no node is made.
#[inline(always)]
fn directly(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
    let mut s = buffer(m);
    push_arguments(m, g, cx, eager, e, t, &mut s);
    let f = stop(m, g, cx, eager, e, kid(t, 0));
    let r = apply(m, g, cx, eager, false, f, &mut s).0;
    release(m, s);
    r
}

/// What a text comes to.
pub fn head(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
    let v = if tag(t) == PROJ {
        stop(m, g, cx, eager, e, t)
    } else if how::is_operation(&m.adv, eager, t) {
        operation(m, g, cx, true, e, t)
    } else if tag(t) == APP && how::is_direct(&m.adv, eager, t) {
        directly(m, g, cx, eager, e, t)
    } else {
        later(m, e, t)
    };
    normal(m, g, cx, eager, v)
}

#[inline(always)]
fn principal(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
    if tag(t) == BVAR {
        normal(m, g, cx, eager, lookup(e, aux(t) as usize))
    } else {
        knot::eval_head(m, g, cx, eager, e, t)
    }
}

#[inline(always)]
fn argument(m: &mut M, g: &G, cx: T, eager: bool, strict: bool, e: &Env, t: T) -> T {
    if strict {
        principal(m, g, cx, eager, e, t)
    } else if how::is_operation(&m.adv, eager, t) && !advice::put_off(t) {
        knot::eval_operation(m, g, cx, false, e, t)
    } else {
        later(m, e, t)
    }
}

/// The head form if it has been computed, else the value.
#[inline(always)]
fn so_far(m: &M, cx: T, v: T) -> T {
    let r = known(m, cx, v);
    if is_none(r) { v } else { r }
}

/// An operation at two texts: its answer if that is cheap. `strict`: they are forced from the left, as long as they are numerals.
pub fn operation(m: &mut M, g: &G, cx: T, strict: bool, e: &Env, t: T) -> T {
    let c = kid(t, 0);
    assert!(tag(t) == APP && len(t) == 3 && closed(c) && !has_params(c));
    let x = argument(m, g, cx, true, strict, e, kid(t, 1));
    let y = argument(m, g, cx, true, how::goes_on(strict, x), e, kid(t, 2));
    let (a, b) = (so_far(m, cx, x), so_far(m, cx, y));
    let r = native::at_sight(m, g, c, a, b);
    if !is_none(r) {
        return r;
    }
    let f = later(m, e, c);
    mk3(m, APP, 0, f, x, y)
}

#[inline(always)]
fn push_arguments(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T, s: &mut Vec<T>) {
    let first = how::needed_first(&m.adv, g, cx, eager, e, t);
    let mut i = len(t);
    while i > 1 {
        i -= 1;
        s.push(argument(m, g, cx, eager, i == first, e, kid(t, i)));
    }
}

/// Takes the scrutinee of the cases `t` to its end, in its place. The answer is the constructor that it is, or none.
#[inline(always)]
fn scrutinize(m: &mut M, g: &G, cx: T, eager: bool, t: T, s: &mut Vec<T>) -> T {
    let n = indices(g, t);
    if n >= s.len() {
        return none();
    }
    let at = s.len() - 1 - n;
    let on = normal(m, g, cx, eager, s[at]);
    replace(s, at, on);
    if tag(on) == CON {
        on
    } else if native::is_literal(on) {
        native::peel(m, g, on)
    } else {
        none()
    }
}

/// The value of a text at which the machine stops.
#[inline(always)]
fn stop(m: &mut M, g: &G, cx: T, eager: bool, e: &Env, t: T) -> T {
    if tag(t) == PROJ {
        let r = principal(m, g, cx, eager, e, kid(t, 0));
        project(m, r, aux(t)).0
    } else if how::layered(t) {
        layer(m, e, t)
    } else {
        later(m, e, t)
    }
}

/// Runs a text until its head is a value.
fn run(m: &mut M, g: &G, cx: T, eager: bool, e: &mut Env, mut t: T, s: &mut Vec<T>) -> T {
    loop {
        let k = tag(t);
        if k == APP {
            if how::is_operation(&m.adv, eager, t) {
                return operation(m, g, cx, true, e, t);
            }
            push_arguments(m, g, cx, eager, e, t, s);
            t = kid(t, 0);
        } else if (k == LAM || k == LAMP) && s.len() > 0 {
            bind(e, pop(s));
            t = kid(t, (k - LAM) as usize);
        } else if k == CASES {
            let con = scrutinize(m, g, cx, eager, t, s);
            if is_none(con) {
                return later(m, e, t);
            }
            t = iota(m, g, e, t, none(), con, s);
        } else if k == LET {
            let x = if mask(kid(t, 2)) & 1 == 0 {
                none()
            } else {
                later(m, e, kid(t, 1))
            };
            bind(e, x);
            t = kid(t, 2);
        } else if k == THE {
            t = kid(t, 1);
        } else {
            return stop(m, g, cx, eager, e, t);
        }
    }
}

/// The same of a value's own text.
#[inline(always)]
fn run_value(m: &mut M, g: &G, cx: T, eager: bool, f: T, s: &mut Vec<T>) -> T {
    let next = code::by_code(m, g, cx, eager, f, s);
    if !is_none(next) {
        return next;
    }
    let mut e = enter(m, f);
    let r = run(m, g, cx, eager, &mut e, text(f), s);
    leave(m, e);
    r
}

// A value at arguments. Each rule gives the next head, or none if the head is stuck.

#[inline(always)]
fn went(v: T) -> T {
    assert!(!is_none(v));
    v
}

/// The eliminator at a formal composite or coercion, or at a path constructor.
fn higher(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
    let n = indices(g, text(f)) + 1;
    if n > s.len() || !how::is_higher(s[s.len() - n]) {
        return none();
    }
    let cases = expose(m, f);
    assert!(tag(cases) == CASES && len(cases) > 0);
    let mut kids = buffer(m);
    push_kids(&mut kids, cases, 0, len(cases));
    push_top(&mut kids, s, n);
    let whole = finish(m, APP, 0, kids);
    let r = kan::eliminate(m, g, cx, whole);
    if !is_none(r) {
        s.truncate(s.len() - n);
    }
    r
}

/// `fire`: also in a hypothesis, and at what is no point.
#[inline(always)]
fn cases(m: &mut M, g: &G, cx: T, eager: bool, fire: bool, f: T, s: &mut Vec<T>) -> T {
    let con = scrutinize(m, g, cx, eager, text(f), s);
    if is_none(con) {
        return higher(m, g, cx, f, s);
    }
    if !fire && how::recurs(g, text(f), con) {
        return none();
    }
    let next = code::by_code(m, g, cx, eager, f, s);
    if !is_none(next) {
        return next;
    }
    let mut e = enter(m, f);
    let t = iota(m, g, &mut e, text(f), f, con, s);
    let r = run(m, g, cx, eager, &mut e, t, s);
    leave(m, e);
    went(r)
}

fn body(m: &mut M, g: &G, cx: T, c: T) -> T {
    let t = globals::body_text(m, g, cx, c);
    if is_none(t) {
        t
    } else {
        at_levels(m, kid(c, 0), t)
    }
}

/// An operation's answer, or else a definition's body.
fn unfold(m: &mut M, g: &G, cx: T, c: T, s: &mut Vec<T>) -> T {
    let n = native::arity(g, c);
    if n > s.len() {
        return none();
    }
    if n > 0 {
        let call = spine(m, APP, c, s, n);
        let r = native::operate(m, g, cx, call);
        if !is_none(r) {
            s.truncate(s.len() - n);
            return r;
        }
        if advice::cut(&m.adv) {
            return none();
        }
    }
    body(m, g, cx, c)
}

/// The answer of an operation at the first two arguments, if they are short numerals.
fn short_answer(m: &mut M, g: &G, cx: T, c: T, s: &mut Vec<T>) -> T {
    let n = s.len() - 2;
    let x = whnf(m, g, cx, s[n + 1]);
    if tag(x) != NAT {
        return none();
    }
    let y = whnf(m, g, cx, s[n]);
    let r = native::at_sight(m, g, c, x, y);
    if !is_none(r) {
        s.truncate(n);
    }
    r
}

/// A constant that is its own head form.
fn rigid(m: &mut M, g: &G, cx: T, fresh: bool, c: T, s: &mut Vec<T>) -> T {
    if how::on_numerals(&mut m.adv, g, c, s.len()) {
        let r = short_answer(m, g, cx, c, s);
        if !is_none(r) {
            return r;
        }
    }
    if fresh {
        unfold(m, g, cx, c, s)
    } else {
        object(m, c, s)
    }
}

/// The whole application as a node, whose cell shares it.
#[inline(always)]
fn object(m: &mut M, f: T, s: &mut Vec<T>) -> T {
    let r = spine(m, APP, f, s, s.len());
    s.truncate(0);
    r
}

/// A call is made as a node of the arguments that the body binds; `fresh`: it is that node.
#[inline(always)]
fn call(m: &mut M, g: &G, cx: T, fresh: bool, c: T, s: &mut Vec<T>) -> T {
    let f = went(whnf(m, g, cx, c));
    if same(f, c) {
        return rigid(m, g, cx, fresh, c, s);
    }
    let n = how::shared_call(&mut m.adv, g, cx, fresh, c, f, s.len());
    if n == 0 {
        return f;
    }
    let part = spine(m, APP, c, s, n);
    s.truncate(s.len() - n);
    if s.len() == 0 {
        part
    } else {
        went(whnf(m, g, cx, part))
    }
}

fn saturate(m: &mut M, g: &G, c: T, s: &mut Vec<T>) -> T {
    let n = how::shared(g, c);
    if n > s.len() {
        return none();
    }
    let f = spine(m, CASES, c, s, n);
    s.truncate(s.len() - n);
    f
}

fn path_constructor(m: &mut M, g: &G, cx: T, c: T, s: &mut Vec<T>) -> T {
    let v = spine(m, APP, c, s, s.len());
    let r = cube::on_face(m, g, cx, v);
    if !is_none(r) {
        s.truncate(0);
    }
    r
}

/// Forces an argument that every case of a recursion needs, so that no chain of thunks grows in it, and those that are short sums,
/// so that equal calls are one node.
#[inline(always)]
fn accumulate(m: &mut M, g: &G, cx: T, eager: bool, fresh: bool, f: T, s: &mut Vec<T>) {
    let needed = how::accumulator(&mut m.adv, g, eager, fresh, f, s);
    let mut at = how::first_looked_at(eager, fresh, s.len());
    while at < s.len() {
        if how::is_due(g, at == needed, s[at]) {
            let v = whnf(m, g, cx, s[at]);
            replace(s, at, v);
        }
        at += 1;
    }
}

/// Any other head is taken to its end first.
#[inline(always)]
fn function(m: &mut M, g: &G, cx: T, eager: bool, f: T, s: &mut Vec<T>) -> T {
    let h = if how::flattened(f) {
        f
    } else {
        normal(m, g, cx, eager, f)
    };
    if tag(h) == APP {
        push_back(s, h, 1);
        went(kid(h, 0))
    } else if same(h, f) {
        none()
    } else {
        h
    }
}

#[inline(always)]
fn advance(m: &mut M, g: &G, cx: T, eager: bool, fresh: bool, f: T, s: &mut Vec<T>) -> T {
    let k = former(f);
    if k == LAM || k == LAMP {
        went(run_value(m, g, cx, eager, f, s))
    } else if k == CASES {
        accumulate(m, g, cx, eager, fresh, f, s);
        if how::shared_cases(&mut m.adv, eager, fresh, f, s) {
            object(m, f, s)
        } else {
            cases(m, g, cx, eager, eager, f, s)
        }
    } else if tag(f) == DEF {
        if eager {
            call(m, g, cx, fresh, f, s)
        } else {
            none()
        }
    } else if tag(f) == ELIM {
        saturate(m, g, f, s)
    } else if tag(f) == PATHCON {
        path_constructor(m, g, cx, f, s)
    } else {
        function(m, g, cx, eager, f, s)
    }
}

/// Until the arguments are used up, or the head is stuck.
fn apply(
    m: &mut M,
    g: &G,
    cx: T,
    eager: bool,
    mut fresh: bool,
    mut f: T,
    s: &mut Vec<T>,
) -> (T, bool) {
    while s.len() > 0 {
        let next = if advice::tick(&mut m.adv, 1) {
            none()
        } else {
            advance(m, g, cx, eager, fresh, f, s)
        };
        if is_none(next) {
            return (spine(m, APP, f, s, s.len()), true);
        }
        f = next;
        fresh = false;
    }
    (f, false)
}

pub fn applied(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
    apply(m, g, cx, true, false, f, s).0
}

// A value alone.

#[inline(always)]
fn or_rest(r: T, v: T) -> (T, bool) {
    if is_none(r) { (v, true) } else { (r, false) }
}

/// The place of what a value eliminates; its length if it is no elimination.
pub fn principal_at(g: &G, v: T) -> usize {
    match tag(v) {
        APP => how::principal_of_application(g, v),
        PROJ | EAPP | OUTS => 0,
        VPROJ => 4,
        CAP => 5,
        _ => len(v),
    }
}

fn frame_on(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
    let at = principal_at(g, v);
    let p = normal(m, g, cx, eager, kid(v, at));
    let w = with_kid(m, v, at, p);
    or_rest(cube::eliminate(m, g, cx, w), w)
}

/// An EAPP, OUTS, VPROJ or CAP. Its boundary is looked at before its principal is unfolded.
fn frame(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
    let (w, end) = frame_on(m, g, cx, false, v);
    if eager && end {
        frame_on(m, g, cx, true, w)
    } else {
        (w, end)
    }
}

fn reduce_cube(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
    let r = cube::on_face(m, g, cx, v);
    if !is_none(r) {
        (r, false)
    } else if tag(v) == VPROJ || tag(v) == CAP {
        frame(m, g, cx, eager, v)
    } else if how::is_internal(v) {
        or_rest(kan::named(m, g, cx, v), v)
    } else if how::computes(eager, v) {
        or_rest(kan::compute(m, g, cx, v), v)
    } else {
        (v, true)
    }
}

fn reduce_other(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
    let k = tag(v);
    if k == PROJ {
        let r = normal(m, g, cx, eager, kid(v, 0));
        project(m, r, aux(v))
    } else if k == DEF {
        if eager && native::arity(g, v) == 0 {
            or_rest(body(m, g, cx, v), v)
        } else {
            (v, true)
        }
    } else if k == EAPP || k == OUTS {
        frame(m, g, cx, eager, v)
    } else {
        reduce_cube(m, g, cx, eager, v)
    }
}

#[inline(always)]
fn reduce(m: &mut M, g: &G, cx: T, eager: bool, v: T) -> (T, bool) {
    if tag(v) != APP && !how::is_text(v) {
        return reduce_other(m, g, cx, eager, v);
    }
    let mut s = buffer(m);
    let f = if tag(v) == APP {
        push_back(&mut s, v, 1);
        kid(v, 0)
    } else {
        run_value(m, g, cx, eager, v, &mut s)
    };
    let r = apply(m, g, cx, eager, tag(v) == APP, f, &mut s);
    release(m, s);
    r
}

// For conversion.

/// Whether `whnf` may change a value that `opened` gave.
pub fn waits(m: &mut M, g: &G, cx: T, mut v: T) -> bool {
    loop {
        let r = known(m, cx, v);
        if !is_none(r) {
            return !same(r, v);
        }
        let at = principal_at(g, v);
        if at >= len(v) || tag(kid(v, at)) == DEF && tag(v) == APP && at == 0 {
            return how::head_waits(&mut m.adv, g, cx, v);
        }
        v = kid(v, at);
        if how::is_data(v) {
            return true;
        }
    }
}

/// One step of an application, in which the principal has taken its own.
fn fire(m: &mut M, g: &G, cx: T, v: T) -> T {
    let mut s = buffer(m);
    push_back(&mut s, v, 1);
    let h = kid(v, 0);
    let f = if former(h) == CASES {
        cases(m, g, cx, false, true, h, &mut s)
    } else if tag(h) == DEF {
        unfold(m, g, cx, h, &mut s)
    } else {
        none()
    };
    let r = if is_none(f) {
        v
    } else {
        apply(m, g, cx, false, false, f, &mut s).0
    };
    release(m, s);
    r
}

/// The elimination `v` on `p` in place of its principal, opened.
pub fn replay(m: &mut M, g: &G, cx: T, v: T, p: T) -> T {
    let at = principal_at(g, v);
    let w = with_kid(m, v, at, p);
    let r = if at > 0 && tag(w) == APP {
        fire(m, g, cx, w)
    } else {
        w
    };
    opened(m, g, cx, r)
}

fn step_anew(m: &mut M, g: &G, cx: T, v: T) -> T {
    let at = principal_at(g, v);
    let r = if at >= len(v) {
        reduce_other(m, g, cx, true, v).0
    } else if tag(v) == APP && how::fires(v, at) {
        fire(m, g, cx, v)
    } else {
        let p = knot::eval_step(m, g, cx, kid(v, at));
        replay(m, g, cx, v, p)
    };
    opened(m, g, cx, r)
}

/// One step of what waits, opened.
pub fn step(m: &mut M, g: &G, cx: T, v: T) -> T {
    if how::inert(v) || advice::tick(&mut m.adv, 1) {
        return v;
    }
    let cx = cof::narrow(cx, marks(v));
    let known = store::get(&m.memo, MEMO_STEP, cx, v, none(), none());
    if !is_none(known) {
        return known;
    }
    let r = step_anew(m, g, cx, v);
    if same(r, v) {
        return whnf(m, g, cx, v);
    }
    if !advice::cut(&m.adv) {
        store::put(&mut m.memo, MEMO_STEP, cx, v, none(), none(), r);
    }
    r
}
