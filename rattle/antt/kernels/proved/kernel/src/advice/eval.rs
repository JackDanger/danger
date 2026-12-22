// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::{decl, globals, iota as rule, native};

/// What a task has seen of a definition.
#[derive(Clone, Copy, Default)]
struct Seen {
    /// the task and the id
    key: u64,
    calls: u16,
    /// if its calls get no node: a bound on the work that is then done again
    cost: u16,
    /// how many arguments its body binds, and the one (from 1) whose head form it needs first
    takes: u8,
    first: u8,
    /// if `first` may rest on an open seal, the set of symbols under which it is known to apply (`NO_SET`: none yet); else 0
    set: u32,
    /// an operation on two numerals
    operation: bool,
    /// a caller's `cost` counts on its nodes
    pinned: bool,
}

/// The set of symbols that holds. Inlined, it widens the evaluator's stack frames.
#[inline(never)]
fn symbols(cx: T) -> u64 {
    cof::set_of(cx)
}

/// No set of symbols has this number.
const NO_SET: u32 = u32::MAX;

impl Seen {
    /// Whether `first` applies.
    #[inline(always)]
    fn holds(&self, cx: T) -> bool {
        self.set == 0 || u64::from(self.set) == symbols(cx)
    }
}

const ROWS: usize = 1 << 12;
/// From so many calls on, a body is looked at.
const HOT: u16 = 24;
const CHEAP: u32 = 400;

pub struct State {
    task: u64,
    seen: Box<[Seen; ROWS]>,
    loops: Jotter<Loop>,
    /// the task has found an accumulator
    looping: bool,
}

impl Default for State {
    fn default() -> State {
        State {
            task: 1 << 32,
            seen: Box::new([Seen::default(); ROWS]),
            loops: Jotter::default(),
            looping: false,
        }
    }
}

impl State {
    pub fn begin_task(&mut self) {
        self.task = self.task.wrapping_add(1 << 32);
        self.looping = false;
        self.loops.clear();
    }

    #[inline(always)]
    fn of(&self, c: T) -> Option<&Seen> {
        (tag(c) == DEF)
            .then(|| &self.seen[aux(c) as usize % ROWS])
            .filter(|row| row.key == self.task | aux(c))
    }

    /// A row stays the first comer's for the task.
    #[inline(always)]
    fn row(&mut self, c: T) -> Option<&mut Seen> {
        let (row, key) = (&mut self.seen[aux(c) as usize % ROWS], self.task | aux(c));
        if row.key >> 32 != key >> 32 {
            *row = Seen {
                key,
                ..Seen::default()
            };
        }
        (row.key == key).then_some(row)
    }

    /// The variable whose head form the text needs before anything can be stuck, if each row passed to `each` applies.
    fn demand(&self, g: &G, mut t: T, each: &mut dyn FnMut(&Seen)) -> Option<u64> {
        let mut lets = 0;
        for steps in 0..32 {
            t = match tag(t) {
                // (one in the last place is better left to the loop)
                BVAR => return aux(t).checked_sub(lets).filter(|_| steps > lets),
                PROJ => kid(t, 0),
                THE => kid(t, 1),
                LET => {
                    lets += 1;
                    kid(t, 2)
                }
                APP => {
                    let at = self.first(g, t, |row| (each(row), true).1);
                    kid(t, Some(at).filter(|&at| at > 0 && at < len(t))?)
                }
                _ => return None,
            };
        }
        None
    }

    #[inline(always)]
    fn first(&self, g: &G, t: T, applies: impl FnOnce(&Seen) -> bool) -> usize {
        let h = kid(t, 0);
        if tag(h) == CASES {
            return 1 + rule::indices(g, h);
        }
        self.of(h)
            .filter(|row| len(t) > row.takes as usize && applies(row))
            .map_or(0, |row| row.first as usize)
    }

    /// A bound on the work of the text, of weight below 255, that no node's cell shares.
    fn cost(&mut self, t: T) -> u32 {
        let below = |s: &mut State, from| (from..len(t)).map(|k| s.cost(kid(t, k))).sum::<u32>();
        match tag(t) {
            APP if tag(kid(t, 0)) == DEF => {
                let own = self.row(kid(t, 0)).map_or(0, |row| {
                    row.pinned = true;
                    if len(t) > 1 + row.takes as usize {
                        CHEAP
                    } else {
                        row.cost as u32
                    }
                });
                2 + own + below(self, 1)
            }
            APP if !matches!(tag(kid(t, 0)), CASES | DATA | RECORD) => CHEAP,
            CLO | WCLO => CHEAP,
            k if k == FVAR || k == PI || (LEVELED..BINDERS).contains(&k) => 1,
            _ => 1 + below(self, 0),
        }
    }

    /// Whether the text, run to its end on closed values, is sure to force the variable `x`. So does
    /// each variable in `hyps` with its argument `k`. From `depth` on the variables are those that `base` holds.
    fn needs(&self, g: &G, base: T, t: T, at: Sought, fuel: &mut u32) -> bool {
        *fuel = fuel.saturating_sub(1);
        if *fuel == 0 || at.x >= 64 || mask(t) >> at.x & 1 == 0 {
            return false;
        }
        let h = if tag(t) == APP { kid(t, 0) } else { t };
        match (tag(t), tag(h)) {
            (BVAR, _) => true,
            (PROJ, _) => self.needs(g, base, kid(t, 0), at, fuel),
            (THE, _) => self.needs(g, base, kid(t, 1), at, fuel),
            (LET, _) => {
                self.needs(g, base, kid(t, 2), at.under(1), fuel)
                    || self.needs(
                        g,
                        base,
                        kid(t, 2),
                        Sought {
                            x: 0,
                            ..at.under(1)
                        },
                        fuel,
                    ) && self.needs(g, base, kid(t, 1), at, fuel)
            }
            (APP, BVAR) if aux(h) < 64 && at.hyps >> aux(h) & 1 == 1 => {
                at.k < len(t) && self.needs(g, base, kid(t, at.k), at, fuel)
            }
            (APP, BVAR | DEF) => {
                let held = Env {
                    vals: Vec::new(),
                    base,
                    lv: none(),
                };
                let f = match aux(h).checked_sub(at.depth) {
                    _ if tag(h) == DEF => h,
                    Some(i) => lookup(&held, i as usize),
                    None => return false,
                };
                (1..len(t)).any(|j| {
                    self.needs(g, base, kid(t, j), at, fuel)
                        && self.forces(g, f, len(t) - 1, j, fuel)
                })
            }
            (APP, CASES) if len(t) == 2 + rule::indices(g, h) => {
                self.needs(g, base, kid(t, len(t) - 1), at, fuel)
                    || methods(g, h, 0).all(|it| {
                        it.is_some_and(|(body, n, _)| self.needs(g, base, body, at.under(n), fuel))
                    })
            }
            _ => false,
        }
    }

    /// The same of the function `f` at `n` arguments, and argument `j` (from 1).
    fn forces(&self, g: &G, f: T, n: usize, j: usize, fuel: &mut u32) -> bool {
        let mut t = text(f);
        if tag(f) == DEF {
            match native::binding(g, f) % 32 {
                0 => t = kid(globals::find(g, DEF, aux(f)), 1),
                op => return op < 15 && n == 2,
            }
        }
        if tag(t) == DEF || tag(t) == APP && tag(kid(t, 0)) == DEF {
            let given = if tag(t) == APP { len(t) - 1 } else { 0 };
            *fuel = fuel.saturating_sub(1);
            return *fuel > 0
                && self.forces(
                    g,
                    if given > 0 { kid(t, 0) } else { t },
                    n + given,
                    j + given,
                    fuel,
                );
        }
        let (bound, more) = takes(t, n);
        (0..bound).for_each(|_| t = kid(t, len(t) - 1));
        if j > bound {
            return tag(t) == APP
                && len(t) == 2
                && tag(kid(t, 0)) == CASES
                && self.carries(g, none(), kid(t, 0), n - bound, j - bound, fuel);
        }
        !more
            && self.needs(
                g,
                f,
                t,
                Sought {
                    x: (bound - j) as u64,
                    hyps: 0,
                    k: 0,
                    depth: bound as u64,
                },
                fuel,
            )
    }

    /// The same of cases at `n` arguments past the scrutinee.
    pub fn carries(&self, g: &G, base: T, t: T, n: usize, k: usize, fuel: &mut u32) -> bool {
        let x = (n - k) as u64;
        methods(g, t, n).all(|it| {
            it.is_some_and(|(body, depth, hyps)| {
                self.needs(g, base, body, Sought { x, hyps, k, depth }, fuel)
            })
        })
    }

    /// A row that does not hold under these symbols moves to them once its `first` is found there too.
    #[cold]
    fn study(&mut self, g: &G, cx: T, c: T, mut t: T, takes: usize) {
        let entry = globals::find(g, DEF, aux(c));
        // (if `t` is not the body itself, the way to it may have gone through a seal)
        let mut sealed = !is_none(kid(entry, 2)) || !same(kid(entry, 1), t);
        let mut holds = true;
        for _ in 0..takes {
            t = kid(t, len(t) - 1);
        }
        let first = self
            .demand(g, t, &mut |row| {
                (sealed, holds) = (sealed || row.set != 0, holds && row.holds(cx))
            })
            .and_then(|x| (takes as u64).checked_sub(x))
            .unwrap_or(0);
        if let Some(row) = self.row(c).filter(|row| row.set != 0) {
            if holds && (first, takes) == (row.first.into(), row.takes.into()) {
                row.set = symbols(cx) as u32;
            }
            return;
        }
        let cost = if weight(t) < 255 { self.cost(t) } else { CHEAP };
        if let Some(row) = self.row(c) {
            row.first = first as u8;
            row.set = match (sealed && first > 0, holds) {
                (false, _) => 0,
                (true, true) => symbols(cx) as u32,
                (true, false) => NO_SET,
            };
            row.cost = if cost < CHEAP && !row.pinned {
                cost as u16
            } else {
                0
            };
        }
    }
}

#[derive(Clone, Copy)]
struct Sought {
    x: u64,
    hyps: u64,
    k: usize,
    depth: u64,
}

impl Sought {
    fn under(self, n: u64) -> Sought {
        Sought {
            x: self.x + n,
            hyps: self.hyps.checked_shl(n as u32).unwrap_or(0),
            k: self.k,
            depth: self.depth + n,
        }
    }
}

/// Of each method that binds its fields and `more` arguments: its body, how many variables that is under, and the hypotheses.
fn methods(g: &G, t: T, more: usize) -> impl Iterator<Item = Option<(T, u64, u64)>> {
    let d = rule::declaration(g, t);
    (0..decl::nc(d)).map(move |at| {
        let c = decl::con(d, at);
        let fields = (0..decl::nf(c)).flat_map(|j| 0..1 + u64::from(aux(decl::field(c, j)) != 0));
        let start = (kid(t, len(t) - decl::nc(d) + at), 0, 0u64);
        (fields.chain((0..more).map(|_| 0))).try_fold(start, |(t, n, hyps), h| {
            (tag(t) == LAM).then(|| (kid(t, 0), n + 1, hyps << 1 | h))
        })
    })
}

/// What a task has seen of a recursion on closed values.
#[derive(Clone, Copy, Default)]
struct Loop {
    calls: u64,
    /// how many arguments it has past the scrutinee, and the one (from 1) that every case needs
    args: usize,
    needed: usize,
}

#[inline(always)]
fn loop_of(a: &Advice, f: T, args: usize) -> Option<Loop> {
    a.eval
        .loops
        .get(store::word(f))
        .filter(|it| it.args == args)
}

/// The place of an argument that a long recursion on closed values will force; or one past the stack.
#[inline(always)]
pub fn accumulator(a: &mut Advice, g: &G, eager: bool, fresh: bool, f: T, s: &Vec<T>) -> usize {
    if !eager || fresh || s.len() < 2 || top(f) != 0 || top(s[s.len() - 1]) != 0 {
        return s.len();
    }
    let args = s.len() - 1;
    let mut it = loop_of(a, f, args).unwrap_or(Loop {
        args,
        ..Loop::default()
    });
    it.calls += 1;
    if it.calls == 64 && rule::indices(g, text(f)) == 0 {
        let grows =
            |&k: &usize| !inert(s[args - k]) && a.eval.carries(g, f, text(f), args, k, &mut 512);
        it.needed = (1..=args.min(16)).find(grows).unwrap_or(0);
        a.eval.looping = true;
    }
    a.eval.loops.replace(store::word(f), it);
    match it.needed {
        k if 0 < k && top(s[args - k]) == 0 => args - k,
        _ => s.len(),
    }
}

#[inline(always)]
pub fn first_looked_at(eager: bool, fresh: bool, args: usize) -> usize {
    if eager && !fresh {
        args.saturating_sub(17)
    } else {
        args
    }
}

/// Operations on short numerals, nested at most so deep; no power and no shift to the left.
fn is_sum(g: &G, v: T, depth: u32) -> bool {
    let operand = |k| tag(kid(v, k)) == NAT || depth > 0 && is_sum(g, kid(v, k), depth - 1);
    tag(v) == APP
        && len(v) == 3
        && matches!(native::binding(g, kid(v, 0)) % 32, 1..=6 | 8..=12 | 14)
        && operand(1)
        && operand(2)
}

#[inline(always)]
pub fn is_due(g: &G, needed: bool, v: T) -> bool {
    needed || tag(v) == APP && len(v) == 3 && top(v) == 0 && is_sum(g, v, 2)
}

/// The text is an operation on numerals, which the task has met, at two arguments.
#[inline(always)]
pub fn is_operation(a: &Advice, eager: bool, t: T) -> bool {
    eager
        && tag(t) == APP
        && len(t) == 3
        && a.eval.of(kid(t, 0)).is_some_and(|row| row.operation)
        && !closed(t)
        && !put_off(t)
}

#[inline(always)]
pub fn goes_on(strict: bool, x: T) -> bool {
    strict && matches!(tag(x), NAT | BIG)
}

#[inline(always)]
pub fn on_numerals(a: &mut Advice, g: &G, c: T, args: usize) -> bool {
    let it = args == 2 && (1..15).contains(&(native::binding(g, c) % 32));
    if let (true, Some(row)) = (it, a.eval.row(c)) {
        (row.operation, row.takes, row.first) = (true, 2, 1);
    }
    it
}

/// The application is run as it stands: it is a call, which gets a node of its own if it is worth one.
#[inline(always)]
pub fn is_direct(a: &Advice, eager: bool, t: T) -> bool {
    eager
        && !closed(t)
        && !put_off(t)
        && a.eval
            .of(kid(t, 0))
            .is_some_and(|row| row.calls == HOT && len(t) == 1 + row.takes as usize)
}

/// The kid of the application whose head form is needed first; or 0.
#[inline(always)]
pub fn needed_first(a: &Advice, g: &G, cx: T, eager: bool, e: &Env, t: T) -> usize {
    if !eager {
        return 0;
    }
    if a.eval.looping && tag(kid(t, 0)) == BVAR {
        let h = lookup(e, aux(kid(t, 0)) as usize);
        let closed = tag(h) == APP
            && len(h) == 2
            && top(h) == 0
            && e.vals.iter().rev().take(8).all(|&v| top(v) == 0);
        return if closed {
            loop_of(a, kid(h, 0), len(t) - 1).map_or(0, |it| it.needed)
        } else {
            0
        };
    }
    a.eval.first(g, t, |row| row.holds(cx))
}

const fn set(tags: &[u8]) -> [bool; 256] {
    let (mut all, mut k) = ([false; 256], 0);
    while k < tags.len() {
        all[tags[k] as usize] = true;
        k += 1;
    }
    all
}

pub(super) static MOVES: [bool; 256] = set(&[
    CLO, WCLO, APP, THE, PROJ, OUTS, EAPP, SPLIT, COE, HCOM, VTY, VIN, VPROJ, FCOM, BOX, CAP, CON1,
    UNCON, FHCOM, LCOE, DEF, DATA1, PCON1, ELIM1, FCOE, TCOE, LET,
]);
static HOLDS: [bool; 256] = set(&[PI, LAM, LAMP, ELAM, EXT, CASES]);
static RIGID: [bool; 256] = set(&[FVAR, DATA, RECORD]);

/// No rule applies, as a glance shows.
#[inline(always)]
pub fn inert(v: T) -> bool {
    match tag(v) {
        k if !MOVES[k as usize] => true,
        CLO | WCLO => HOLDS[tag(kid(v, 0)) as usize],
        APP => RIGID[tag(kid(v, 0)) as usize],
        _ => false,
    }
}

#[inline(always)]
pub fn is_text(v: T) -> bool {
    matches!(tag(v), CLO | WCLO | LET | THE)
}

/// The text is wanted as a node, which `later` might not give.
#[inline(always)]
pub fn layered(t: T) -> bool {
    tag(t) != BVAR && tag(t) < BINDERS && (!closed(t) || put_off(t))
}

pub fn is_kan(v: T) -> bool {
    matches!(tag(v), COE | HCOM | TCOE | LCOE | UNCON)
}

/// An UNCON is always computed: `type_of` knows none, so conversion must not take its fields for neutrals.
pub fn computes(eager: bool, v: T) -> bool {
    eager && is_kan(v) || tag(v) == UNCON
}

pub fn is_internal(v: T) -> bool {
    matches!(tag(v), DATA1 | PCON1 | ELIM1 | CON1)
}

#[inline(always)]
pub fn is_higher(v: T) -> bool {
    matches!(tag(v), FHCOM | FCOE) || tag(v) == APP && tag(kid(v, 0)) == PATHCON
}

/// What an eliminator takes apart.
#[inline(always)]
pub fn is_data(v: T) -> bool {
    matches!(tag(v), CON | NAT | BIG | CHAR | STR) || is_higher(v)
}

#[inline(always)]
pub fn iota(a: &mut Advice, con: T) {
    a.spent += 1;
    door::read(a, DATA, aux(con) / PAIR)
}

/// The method's λs take all fields, and name no hypothesis.
#[inline(always)]
pub fn in_place(mut t: T, c: T) -> bool {
    for j in 0..decl::nf(c) {
        if tag(t) != LAM {
            return false;
        }
        t = kid(t, 0);
        if aux(decl::field(c, j)) != 0 {
            if tag(t) != LAM || mask(kid(t, 0)) & 1 != 0 {
                return false;
            }
            t = kid(t, 0);
        }
    }
    true
}

/// The cases at this constructor may go on to a hypothesis.
pub fn recurs(g: &G, t: T, con: T) -> bool {
    let (d, at) = (rule::declaration(g, t), (aux(con) % PAIR) as usize);
    let c = decl::con(d, at);
    (0..decl::nf(c)).any(|j| aux(decl::field(c, j)) != 0)
        && !in_place(kid(t, len(t) - decl::nc(d) + at), c)
}

/// The number of an ELIM's parameters, motives and methods.
pub fn shared(g: &G, c: T) -> usize {
    decl::ne(globals::find(g, DATA, aux(c) / PAIR))
}

/// How many of so many arguments the text's λs bind, and whether it would bind more.
#[inline(always)]
pub fn takes(mut t: T, most: usize) -> (usize, bool) {
    let mut n = 0;
    while matches!(tag(t), LAM | LAMP) {
        if n == most {
            return (n, true);
        }
        (n, t) = (n + 1, kid(t, (tag(t) - LAM) as usize));
    }
    (n, false)
}

/// At how many arguments a call of the function `f` is made as an object; 0: it is entered.
#[inline(always)]
pub fn shared_call(a: &mut Advice, g: &G, cx: T, fresh: bool, c: T, f: T, args: usize) -> usize {
    let (n, more) = takes(text(f), args);
    if more || n == 0 {
        return 0;
    }
    let mut cheap = false;
    if let (1..256, Some(row)) = (n, a.eval.row(c)) {
        cheap = row.cost > 0;
        if row.calls < HOT {
            (row.calls, row.takes) = (row.calls + 1, n as u8);
            if row.calls == HOT {
                a.eval.study(g, cx, c, text(f), n);
            }
        } else if !row.holds(cx) {
            a.eval.study(g, cx, c, text(f), n);
        }
    }
    if (fresh || cheap) && n == args { 0 } else { n }
}

/// A recursion at its arguments is made as a node.
#[inline(always)]
pub fn shared_cases(_: &mut Advice, eager: bool, fresh: bool, _f: T, _s: &Vec<T>) -> bool {
    eager && !fresh
}

/// The application gives up its arguments without being computed first.
#[inline(always)]
pub fn flattened(f: T) -> bool {
    tag(f) == APP && (tag(kid(f, 0)) == DEF || former(kid(f, 0)) == CASES && len(f) == 2)
}

pub fn principal_of_application(g: &G, v: T) -> usize {
    let h = text(kid(v, 0));
    match tag(h) {
        CASES => (1 + rule::indices(g, h)).min(len(v)),
        _ => 0,
    }
}

/// The application's own rule is the next step.
pub fn fires(v: T, at: usize) -> bool {
    if at == 0 {
        tag(kid(v, 0)) == DEF
    } else {
        is_data(kid(v, at))
    }
}

/// Of what eliminates nothing, or is a call.
pub fn head_waits(a: &mut Advice, g: &G, cx: T, v: T) -> bool {
    let (c, args) = if tag(v) == APP {
        (kid(v, 0), len(v) - 1)
    } else {
        (v, 0)
    };
    if tag(c) != DEF {
        return is_kan(v);
    }
    match native::arity(g, c) {
        0 => door::may_unfold(a, g, cx, c),
        n => n <= args,
    }
}
