// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Running code (lower.rs). A closure that a task has often entered gets code, a block at a time. Its first registers are the
//! closure's kids and the arguments.
use crate::advice::code as how;
use crate::iota::*;
use crate::prelude::*;
use crate::rewrite::*;
use crate::{cof, lower, native};
use store::{get, put};

#[inline(always)]
fn constant(t: T) -> T {
    assert!(top(t) == 0);
    t
}

#[inline(always)]
fn fetch(regs: &Vec<T>, t: T) -> T {
    if tag(t) == FVAR {
        regs[aux(t) as usize]
    } else {
        constant(t)
    }
}

/// The values of the kids of a node.
#[inline(always)]
fn fetch_kids(m: &mut M, regs: &Vec<T>, t: T) -> Vec<T> {
    let (mut kids, mut i, n) = (buffer(m), 0, fixed(t));
    while i < len(t) {
        kids.push(if i < n {
            constant(kid(t, i))
        } else {
            fetch(regs, kid(t, i))
        });
        i += 1;
    }
    kids
}

#[inline(never)]
fn make(m: &mut M, regs: &Vec<T>, t: T) -> T {
    let kids = fetch_kids(m, regs, t);
    finish(m, tag(t), aux(t), kids)
}

/// The head of an application, whose arguments are pushed.
#[inline(always)]
fn fetch_spine(regs: &Vec<T>, t: T, s: &mut Vec<T>) -> T {
    assert!(tag(t) == APP);
    let mut i = len(t);
    while i > 1 {
        i -= 1;
        s.push(fetch(regs, kid(t, i)));
    }
    fetch(regs, kid(t, 0))
}

// Finding code. The row of an entry is a LIST [pattern, block], whose aux is advice's.

/// The row for closures like `f`, at `n` arguments.
#[inline(never)]
fn new_entry(m: &mut M, g: &G, cx: T, f: T, count: T) -> T {
    let n = aux(count) as usize;
    if !how::is_hot(&mut m.adv, f, n) || !knot::shaped(m, kid(f, 0)) {
        return none();
    }
    assert!(fixed(f) == 2);
    let (mut kids, mut s) = (buffer(m), Vec::new());
    kids.push(constant(kid(f, 0)));
    kids.push(constant(kid(f, 1)));
    push_registers(m, &mut kids, 2, len(f));
    let pattern = finish(m, tag(f), aux(f), kids);
    push_registers(m, &mut s, len(f), len(f) + n);
    let state = lower::applied(m, pattern, &s);
    let site = how::begin_entry(&mut m.adv, f, n);
    let code = knot::block(m, g, cx, state, len(f) + n);
    let row = mk2(m, LIST, site, pattern, code);
    if how::end_block(&mut m.adv) {
        put(
            &mut m.memo,
            MEMO_ENTRY,
            cx,
            kid(f, 0),
            kid(f, 1),
            count,
            row,
        );
    }
    row
}

#[inline(always)]
fn entry(m: &mut M, g: &G, cx: T, f: T, n: usize) -> T {
    let (cx, count) = (cof::narrow(cx, 0), mk0(m, NAT, n as u64));
    let row = get(&m.memo, MEMO_ENTRY, cx, kid(f, 0), kid(f, 1), count);
    if is_none(row) {
        return new_entry(m, g, cx, f, count);
    }
    let pattern = kid(row, 0);
    if tag(pattern) == tag(f) && aux(pattern) == aux(f) && len(pattern) == len(f) {
        row
    } else {
        none()
    }
}

#[inline(never)]
fn new_branch(m: &mut M, g: &G, cx: T, switch: T, id: T, key: T, con: u64, to: usize) -> T {
    let mut kids = buffer(m);
    push_registers(m, &mut kids, (aux(switch) / 16) as usize, to);
    let pattern = finish(m, CON, con, kids);
    let state = lower::placed(
        m,
        kid(switch, 1),
        kid(switch, 3),
        aux(kid(switch, 4)) as usize,
        pattern,
    );
    how::begin_branch(&mut m.adv, switch, false);
    let code = knot::block(m, g, cx, state, to);
    if how::end_block(&mut m.adv) {
        put(&mut m.memo, MEMO_BRANCH, cx, switch, id, key, code);
    }
    code
}

/// The block for the constructor `con`, whose fields are in the new registers, up to `to`.
#[inline(always)]
fn branch(m: &mut M, g: &G, cx: T, switch: T, con: u64, to: usize) -> T {
    let (id, key) = (
        mk0(m, NAT, con / PAIR),
        mk0(m, NAT, to as u64 * PAIR + con % PAIR),
    );
    let known = get(&m.memo, MEMO_BRANCH, cx, switch, id, key);
    if is_none(known) {
        new_branch(m, g, cx, switch, id, key, con, to)
    } else {
        known
    }
}

/// The block for a scrutinee that is no constructor.
#[inline(never)]
fn otherwise(m: &mut M, g: &G, cx: T, switch: T) -> T {
    let known = get(&m.memo, MEMO_STUCK, cx, switch, none(), none());
    if !is_none(known) {
        return known;
    }
    how::begin_branch(&mut m.adv, switch, true);
    let code = knot::block(m, g, cx, kid(switch, 1), (aux(switch) / 16) as usize);
    if how::end_block(&mut m.adv) {
        put(&mut m.memo, MEMO_STUCK, cx, switch, none(), none(), code);
    }
    code
}

#[inline(always)]
fn choose(m: &mut M, g: &G, cx: T, switch: T, regs: &mut Vec<T>) -> T {
    let (v, cx) = (fetch(regs, kid(switch, 0)), cof::narrow(cx, 0));
    if tag(v) != CON && !native::is_literal(v) {
        return otherwise(m, g, cx, switch);
    }
    let con = native::take_apart(m, g, v, regs);
    branch(m, g, cx, switch, con, regs.len())
}

// Instructions.

#[inline(always)]
fn kind_of(code: T) -> u8 {
    (aux(code) % 16) as u8
}

#[inline(always)]
fn completed(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
    let v = if s.len() == 0 {
        f
    } else {
        knot::eval_apply(m, g, cx, f, s)
    };
    knot::whnf(m, g, cx, v)
}

/// A call that has come to `r` is made as a node only if it is worth remembering.
#[inline(always)]
fn conclude(m: &mut M, cx: T, regs: &Vec<T>, t: T, r: T, site: u64, began: u64) {
    if how::end_call(&mut m.adv, site, began) {
        let v = make(m, regs, t);
        store::set_cell(&mut m.memo, MEMO_WHNF, cx, v, r);
    }
}

/// The head form of a closure.
#[inline(never)]
fn call(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T) -> T {
    let (row, kids) = (entry(m, g, cx, t, 0), fetch_kids(m, regs, t));
    if is_none(row) || how::is_remembered(&mut m.adv, &m.h, aux(row), t, &kids) {
        let v = finish(m, tag(t), aux(t), kids);
        return knot::whnf(m, g, cx, v);
    }
    let (began, mut s) = (how::begin_call(&mut m.adv), Vec::new());
    let f = knot::execute(m, g, cx, kid(row, 1), kids, &mut s);
    let r = completed(m, g, cx, f, &mut s);
    conclude(m, cx, regs, t, r, aux(row), began);
    r
}

/// A closure; or its head form, where advice bets that this is needed.
#[inline(never)]
fn thunk(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T, note: u64) -> T {
    let outer = how::begin_bet(&mut m.adv, note, regs);
    if outer != 0 {
        let r = call(m, g, cx, regs, t);
        if how::end_bet(&mut m.adv, note, outer, r) {
            return r;
        }
    }
    make(m, regs, t)
}

#[inline(never)]
fn by_node(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T) -> T {
    let v = make(m, regs, t);
    knot::whnf(m, g, cx, v)
}

#[inline(never)]
fn application(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T, site: u64) -> T {
    let mut s = fetch_kids(m, regs, t);
    if how::is_remembered(&mut m.adv, &m.h, site, t, &s) {
        let v = finish(m, tag(t), aux(t), s);
        return knot::whnf(m, g, cx, v);
    }
    s.truncate(0);
    let began = how::begin_call(&mut m.adv);
    let f = fetch_spine(regs, t, &mut s);
    let r = completed(m, g, cx, f, &mut s);
    release(m, s);
    conclude(m, cx, regs, t, r, site, began);
    r
}

#[inline(always)]
fn operation(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T) -> T {
    assert!(tag(t) == APP && len(t) == 3);
    let r = native::at_sight(
        m,
        g,
        constant(kid(t, 0)),
        fetch(regs, kid(t, 1)),
        fetch(regs, kid(t, 2)),
    );
    if is_none(r) {
        by_node(m, g, cx, regs, t)
    } else {
        r
    }
}

#[inline(always)]
fn successor(m: &mut M, g: &G, regs: &Vec<T>, t: T) -> T {
    assert!(tag(t) == CON && len(t) == 1);
    native::successor(m, g, aux(t), fetch(regs, kid(t, 0)))
}

#[inline(always)]
fn field(m: &mut M, g: &G, cx: T, regs: &Vec<T>, t: T) -> T {
    assert!(tag(t) == PROJ && len(t) == 1);
    let v = project(m, fetch(regs, kid(t, 0)), aux(t)).0;
    knot::whnf(m, g, cx, v)
}

#[inline(always)]
fn perform(m: &mut M, g: &G, cx: T, regs: &Vec<T>, kind: u8, code: T) -> T {
    let t = kid(code, 0);
    match kind {
        DO_FORCE => knot::whnf(m, g, cx, fetch(regs, t)),
        DO_FIELD => field(m, g, cx, regs, t),
        DO_OPERATE => operation(m, g, cx, regs, t),
        DO_APPLY => application(m, g, cx, regs, t, aux(kid(code, 2))),
        DO_CALL => call(m, g, cx, regs, t),
        DO_THUNK => thunk(m, g, cx, regs, t, aux(kid(code, 2))),
        DO_COPY => fetch(regs, t),
        DO_COUNT => successor(m, g, regs, t),
        _ => make(m, regs, t),
    }
}

/// Up to an instruction that leaves the entry.
#[inline(always)]
fn proceed(m: &mut M, g: &G, cx: T, mut code: T, regs: &mut Vec<T>) -> T {
    loop {
        let kind = kind_of(code);
        assert!(aux(code) / 16 == regs.len() as u64);
        if kind >= DO_RETURN {
            return code;
        } else if kind == DO_SWITCH {
            code = choose(m, g, cx, code, regs);
        } else {
            let v = perform(m, g, cx, regs, kind, code);
            regs.push(v);
            code = kid(code, 1);
        }
    }
}

#[inline(always)]
fn leaving(regs: &Vec<T>, last: T, s: &mut Vec<T>) -> T {
    if kind_of(last) == DO_JUMP {
        fetch_spine(regs, kid(last, 0), s)
    } else {
        fetch(regs, kid(last, 0))
    }
}

/// What goes on, at the arguments that are pushed.
pub fn execute(m: &mut M, g: &G, cx: T, mut code: T, mut regs: Vec<T>, s: &mut Vec<T>) -> T {
    loop {
        let last = proceed(m, g, cx, code, &mut regs);
        how::ran(&mut m.adv, regs.len());
        if kind_of(last) != DO_TAIL {
            let r = leaving(&regs, last, s);
            release(m, regs);
            return r;
        }
        let t = kid(last, 0);
        let (row, kids) = (entry(m, g, cx, t, 0), fetch_kids(m, &regs, t));
        release(m, regs);
        if is_none(row) || how::pauses(&mut m.adv, &m.h, aux(row), t, &kids) {
            return finish(m, tag(t), aux(t), kids);
        }
        code = kid(row, 1);
        regs = kids;
    }
}

#[inline(never)]
fn start(m: &mut M, g: &G, cx: T, f: T, s: &mut Vec<T>) -> T {
    let row = entry(m, g, cx, f, s.len());
    if is_none(row) || !how::enters(&mut m.adv, row) {
        return none();
    }
    let mut regs = buffer(m);
    push_kids(&mut regs, f, 0, len(f));
    push_all(&mut regs, s);
    s.truncate(0);
    let r = knot::execute(m, g, cx, kid(row, 1), regs, s);
    assert!(!is_none(r));
    r
}

/// The next head of a value's text at its arguments; none if it has no code.
#[inline(always)]
pub fn by_code(m: &mut M, g: &G, cx: T, eager: bool, f: T, s: &mut Vec<T>) -> T {
    if !how::is_warm(&mut m.adv, eager, f, s) {
        return none();
    }
    let closure = if is_closure(f) {
        f
    } else {
        mk2(m, WCLO, 0, f, none())
    };
    start(m, g, cx, closure, s)
}
