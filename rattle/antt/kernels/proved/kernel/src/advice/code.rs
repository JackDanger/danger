// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What gets code, what is put in place in it, and which calls are remembered.
use super::*;
use crate::rewrite::{fixed, is_plain};
use crate::{decl, globals, iota as rule, native};
use std::collections::HashSet;
use store::{Heap, word};

/// A task makes code once it has entered so many texts for their head forms.
const WARM: u64 = 1 << 15;
/// So many entries make a text worth it.
const HOT: u64 = 16;
/// A body of fewer nodes is put in place of its call.
const SMALL: u64 = 40;
/// The instructions on one way through an entry.
const LONG: u64 = 200;
/// Those of a whole entry, past which cases are kept from multiplying.
const LARGE: u64 = 1000;
/// The work that a bet may take.
const BET: u64 = 1024;
/// The same with no sign that the value is needed.
const GUESS: u64 = 48;
/// A call of less work is never remembered.
const CHEAP: u64 = 12;
/// One of this much always is.
const DEAR: u64 = 160;
/// So many calls are worth remembering for one that is found again.
const GAIN: u64 = 2;
/// Where that fails, one in so many still is.
const SAMPLE: u64 = 128;

#[inline(always)]
fn mix(h: u64, w: u64) -> u64 {
    let p = u128::from(h ^ w) * 0x9E37_79B9_7F4A_7C15;
    p as u64 ^ (p >> 64) as u64
}

type Words = HashSet<u64, BuildHasherDefault<Spread>>;

/// What a task has seen of a text.
#[derive(Default)]
struct Site {
    /// how often it was entered with no code, and how many instructions it has
    cold: u64,
    size: u64,
    /// as a thunk: how often it was met, made and forced; the bets lost, and the meeting before which there is no other
    met: u64,
    made: u64,
    forced: u64,
    lost: u32,
    next: u64,
    /// as a call: some were remembered, a dear one too; how many more than paid off
    remembered: bool,
    dear: bool,
    vain: i32,
}

/// A block that is being made.
#[derive(Default)]
struct Block {
    site: usize,
    /// the instructions on the way to here, and since the last: the reductions left, and the turns taken
    steps: u64,
    fuel: u32,
    turns: u32,
    /// the next λ is entered whatever its size; a recursion that is the whole state is taken apart in place
    enters: bool,
    recurs: bool,
    /// the cases at which it begins have no constructor
    stuck: bool,
    /// the last instruction made nothing known
    rests: bool,
    /// the next makes an argument of a recursion (1), which every case needs (2)
    carried: u64,
    /// see `enters`
    passed: bool,
    ways: Vec<usize>,
}

#[derive(Default)]
pub struct State {
    sites: Vec<Site>,
    by_text: HashMap<u64, usize, BuildHasherDefault<Spread>>,
    blocks: Vec<Block>,
    seen: Words,
    unshaped: Words,
    /// the least `top` of what a rule changes
    floor: u64,
    /// the work that remembered calls stand for
    covered: u64,
    /// the turns taken in making code
    effort: u64,
    entries: u64,
    /// the bets under way, which ask for no body that is still to come
    pub bets: u32,
}

impl State {
    pub fn begin_task(&mut self) {
        self.entries = 0;
        if !self.sites.is_empty() {
            *self = State::default();
        }
    }

    fn site(&mut self, f: T, args: usize) -> usize {
        let key = mix(mix(word(kid(f, 1)), word(kid(f, 0))), args as u64);
        *self
            .by_text
            .entry(key)
            .or_insert_with(|| (self.sites.len(), self.sites.push(Site::default())).0)
    }

    fn block(&mut self) -> &mut Block {
        self.blocks.last_mut().expect("a block")
    }

    #[inline(always)]
    fn recalls(&mut self, h: &Heap, site: u64, t: T, kids: &[T], last: bool, now: u64) -> bool {
        let it = &mut self.sites[site as usize];
        let looks = it.remembered && (it.vain < VAIN || it.dear && !last || mix(1, now) % 16 == 0);
        let found = looks && store::is_made(h, tag(t), aux(t), kids);
        if found {
            it.vain = (it.vain - GAIN as i32).max(-1024);
        }
        found
    }

    /// Whether to remember a call that may be worth it.
    #[inline(always)]
    fn keeps(&mut self, site: u64, dear: bool, now: u64) -> bool {
        let it = &mut self.sites[site as usize];
        let kept = dear || it.vain < VAIN || mix(0, now) % SAMPLE == 0;
        if kept {
            (it.remembered, it.dear, it.vain) = (true, it.dear || dear, (it.vain + 1).min(VAIN));
        }
        kept
    }
}

/// After so many calls of a text were remembered in vain, only the dear ones are, and a sample.
const VAIN: i32 = 32;

// States.

pub fn note(forced: bool) -> u64 {
    forced.into()
}

#[inline(always)]
pub fn rule_for(rules: &Vec<(T, T)>, t: T) -> usize {
    rules
        .iter()
        .rposition(|it| same(it.0, t))
        .unwrap_or(rules.len())
}

pub fn place_of(held: &Vec<T>, t: T) -> usize {
    held.iter().position(|&it| same(it, t)).unwrap_or(0)
}

pub fn unchanged(t: T, kids: &Vec<T>) -> bool {
    kids.iter().enumerate().all(|(k, &it)| same(it, kid(t, k)))
}

pub fn begin_rewrite(a: &mut Advice, rules: &Vec<(T, T)>) {
    a.code.floor = rules
        .iter()
        .filter(|it| !same(it.0, it.1))
        .map(|it| top(it.0))
        .min()
        .unwrap_or(u64::MAX)
}

#[inline(always)]
pub fn is_untouched(a: &Advice, t: T) -> bool {
    top(t) < a.code.floor
}

pub fn found_unshaped(a: &mut Advice, t: T) {
    a.code.unshaped.insert(word(t));
}

pub fn begin_walk(a: &mut Advice) {
    a.code.seen.clear()
}

pub fn is_new(a: &mut Advice, t: T) -> bool {
    top(t) != 0 && a.code.seen.insert(word(t))
}

fn is_atom(t: T) -> bool {
    top(t) == 0 || tag(t) == FVAR
}

fn is_ready(t: T) -> bool {
    top(t) == 0 || tag(t) == FVAR && aux(kid(t, 0)) == 1
}

fn is_function(t: T) -> bool {
    matches!(former(t), LAM | LAMP | CASES)
}

fn is_built(t: T) -> bool {
    matches!(tag(t), CON | REC | TUPLE) || is_function(t)
}

/// The method for this constructor may go on to a hypothesis.
fn recurs_at(g: &G, t: T, at: usize) -> bool {
    let d = rule::declaration(g, t);
    let c = decl::con(d, at);
    (0..decl::nf(c)).any(|j| aux(decl::field(c, j)) != 0)
        && !eval::in_place(text(kid(t, len(t) - decl::nc(d) + at)), c)
}

fn is_recursion(g: &G, f: T) -> bool {
    former(f) == CASES
        && (0..decl::nc(rule::declaration(g, text(f)))).any(|at| recurs_at(g, text(f), at))
}

/// A hypothesis that is a function. It is made as eval.rs makes it, which then joins it with its arguments in one call.
fn awaits_arguments(g: &G, t: T) -> bool {
    if tag(t) != APP || len(t) != 2 || !is_recursion(g, kid(t, 0)) {
        return false;
    }
    let cases = text(kid(t, 0));
    let motive = text(kid(cases, 1 + decl::np(rule::declaration(g, cases))));
    tag(motive) == LAM && tag(kid(motive, 0)) == PI
}

/// A type, or a call of what is sealed: likely never to be forced, and cheap if it is.
fn is_idle(a: &mut Advice, g: &G, cx: T, mut t: T) -> bool {
    while is_closure(t) || matches!(tag(t), LAM | APP) {
        t = kid(t, 0);
    }
    if tag(t) != DEF {
        return matches!(
            tag(t),
            PI | EXT | RECTY | TUPLETY | SUB | UNIV | DATA | RECORD
        );
    }
    let entry = globals::find(g, DEF, aux(t));
    let mut ty = kid(entry, 0);
    while matches!(tag(ty), PI | SUB) {
        ty = kid(ty, usize::from(tag(ty) == PI));
    }
    tag(ty) == UNIV || native::binding(g, t) == 0 && door::is_shut(a, cx, entry)
}

/// Whether the text has no more nodes that do something than are left.
fn is_small(a: &mut Advice, g: &G, cx: T, t: T, left: &mut u64) -> bool {
    stack(a);
    if closed(t) || tag(t) == BVAR || is_idle(a, g, cx, t) {
        return true;
    }
    *left = left.saturating_sub(u64::from(tag(t) != LAM));
    *left > 0 && (0..len(t)).all(|k| is_small(a, g, cx, kid(t, k), left))
}

// Turns.

pub fn layered(t: T) -> bool {
    !matches!(tag(t), BVAR | CASES | BINDERS..) && !closed(t)
}

pub fn first_turn(v: T) -> usize {
    match tag(v) {
        APP | PROJ => TURN_OPEN.into(),
        CLO | WCLO | THE if !eval::inert(v) => TURN_ENTER.into(),
        _ => 0,
    }
}

/// After the turn `last` has taken the head from `was` to `f`. 0 is none.
pub fn next_turn(a: &mut Advice, g: &G, cx: T, last: usize, was: T, f: T, s: &Vec<T>) -> usize {
    a.code.effort += 1;
    let it = a.code.block();
    it.fuel = it
        .fuel
        .saturating_sub(matches!(last as u8, TURN_ENTER | TURN_SELECT).into());
    it.turns += 1;
    let deep = it.turns > 400;
    if it.fuel == 0 || cut(a) {
        return 0;
    }
    let (kind, n, turn) = ((last % 8) as u8, s.len(), |kind: u8, n: usize| {
        kind as usize + 8 * n
    });
    let constant = |k: usize| top(f) == 0 && s[n - k..].iter().all(|&v| top(v) == 0);
    if n > 0
        && tag(f) == APP
        && kind != TURN_CALL
        && (len(f) == 2 && is_recursion(g, kid(f, 0)) || len(f) <= native::arity(g, kid(f, 0)))
    {
        return turn(TURN_OPEN, 0);
    }
    if kind != TURN_HEAD
        && kind != TURN_ARGUMENT
        && !(tag(f) == PROJ && same(was, f))
        && (top(f) == 0 || first_turn(f) != 0)
    {
        return turn(TURN_HEAD, 0);
    }
    match former(f) {
        _ if n == 0 => 0,
        LAM | LAMP => {
            let (k, more) = eval::takes(text(f), n);
            let body = (0..k).fold(text(f), |t, _| kid(t, len(t) - 1));
            let enters = std::mem::take(&mut a.code.block().enters);
            if !more && constant(k) {
                turn(TURN_CALL, k)
            } else if enters
                || more
                || top(f) != 0
                || !deep && is_small(a, g, cx, body, &mut { SMALL })
            {
                turn(TURN_ENTER, 0)
            } else {
                0
            }
        }
        CASES => {
            let Some(at) = n.checked_sub(1 + rule::indices(g, text(f))) else {
                return 0;
            };
            let con = match tag(s[at]) {
                _ if kind != TURN_ARGUMENT => return turn(TURN_ARGUMENT, at),
                CON => (aux(s[at]) % PAIR) as usize,
                NAT => usize::from(aux(s[at]) > 0),
                CHAR => 0,
                BIG | STR => 1,
                _ => return 0,
            };
            if top(s[at]) != 0 || !recurs_at(g, text(f), con) {
                turn(TURN_SELECT, 0)
            } else if constant(n) {
                turn(TURN_CALL, n)
            } else {
                0
            }
        }
        DEF if native::arity(g, f) == n => {
            let at = if kind == TURN_ARGUMENT { last / 8 } else { n };
            if constant(n) {
                turn(TURN_CALL, n)
            } else if at > 0 && (at == n || is_ready(s[at])) {
                turn(TURN_ARGUMENT, at - 1)
            } else {
                0
            }
        }
        _ => 0,
    }
}

// Instructions.

pub fn may_move(a: &mut Advice) -> bool {
    let it = a.code.block();
    (it.fuel, it.turns) = (400, 0);
    !it.rests
}

/// Each function answers with the kind of the next instruction, and leaves the way to its part.
struct Plan<'a> {
    a: &'a mut Advice,
    g: &'a G,
    cx: T,
    state: T,
    ways: Vec<usize>,
    at: usize,
    /// the nodes gone through in search of sharing; past a bound, all counts as shared
    walked: usize,
}

impl Plan<'_> {
    /// `rewrite` goes into it.
    fn is_open(&self, t: T) -> bool {
        is_plain(tag(t)) || is_closure(t) && !self.a.code.unshaped.contains(&word(kid(t, 0)))
    }

    fn is_live(&mut self, t: T) -> bool {
        !is_atom(t) && !is_idle(self.a, self.g, self.cx, t)
    }

    /// The first answer for a kid.
    fn any(&mut self, t: T, f: &mut dyn FnMut(&mut Self, usize, T) -> Option<u8>) -> Option<u8> {
        for k in fixed(t)..if self.is_open(t) { len(t) } else { 0 } {
            self.ways.push(k);
            if let Some(kind) = f(self, k, kid(t, k)) {
                return Some(kind);
            }
            self.ways.pop();
        }
        None
    }

    fn reach(&mut self, t: T, all: &mut Words) {
        stack(self.a);
        if !is_atom(t) && all.insert(word(t)) && self.is_live(t) {
            (fixed(t)..len(t)).for_each(|k| self.reach(kid(t, k), all));
        }
    }

    /// Before `t` is outlined, the work that it shares with the rest of the state becomes thunks.
    fn shared(&mut self, t: T) -> Option<u8> {
        if !self.is_live(t) || (fixed(t)..len(t)).all(|k| is_atom(kid(t, k))) {
            return None;
        }
        let mut outside = Words::from_iter([word(t)]);
        let tired = self.walked > 400;
        if !tired {
            self.reach(self.state, &mut outside);
            self.walked += outside.len();
        }
        self.among(
            t,
            &|x| tag(x) != PROJ && !is_built(x) && (tired || outside.contains(&word(x))),
            &mut Words::default(),
        )
    }

    fn among(&mut self, t: T, wanted: &dyn Fn(T) -> bool, seen: &mut Words) -> Option<u8> {
        stack(self.a);
        self.any(
            t,
            &mut |p, _, x| match p.is_live(x) && seen.insert(word(x)) {
                true if wanted(x) => Some(p.value(x)),
                true => p.among(x, wanted, seen),
                false => None,
            },
        )
    }

    fn parts(&mut self, t: T) -> Option<u8> {
        self.any(t, &mut |p, _, x| (!is_atom(x)).then(|| p.value(x)))
    }

    fn is_successor(&self, t: T) -> bool {
        let row = globals::find(self.g, NAT, EXT_NAT);
        tag(t) == CON && !is_none(row) && aux(t) == aux(row) * PAIR + 1
    }

    fn node(&mut self, t: T) -> u8 {
        match self.parts(t) {
            Some(kind) => kind,
            None if self.is_successor(t) => DO_COUNT,
            None if (fixed(t)..len(t)).all(|k| is_atom(kid(t, k))) => DO_MAKE,
            None => DO_THUNK,
        }
    }

    fn value(&mut self, t: T) -> u8 {
        stack(self.a);
        if is_built(t) && self.is_live(t)
            || awaits_arguments(self.g, t)
            || (PRF..=COR).contains(&tag(t))
        {
            self.node(t)
        } else {
            self.shared(t).unwrap_or(DO_THUNK)
        }
    }

    fn last(&self, last: u8, other: u8) -> u8 {
        if self.ways.is_empty() { last } else { other }
    }

    /// The callee's text keeps the functions, types and constants that it is given, but for what changes from turn to turn.
    fn call(&mut self, t: T, recursion: bool) -> u8 {
        if recursion {
            let (h, depth, on) = (kid(t, 0), self.ways.len(), self.at);
            if let Some(kind) =
                self.any(t, &mut |p, k, x| (k > 0 && !is_atom(x)).then(|| p.value(x)))
            {
                let sure = matches!(self.ways[depth..], [k] if on == 1 && self.a.eval.carries(self.g, h, text(h), len(t) - 2, k - 1, &mut 512));
                self.a.code.block().carried = 1 + u64::from(sure);
                return kind;
            }
            if let Some(at) = (1..len(t)).find(|&k| top(kid(t, k)) == 0) {
                self.at = at;
                return DO_COPY;
            }
        }
        self.among(t, &|x| !is_function(x), &mut Words::default())
            .unwrap_or(self.last(DO_TAIL, DO_CALL))
    }

    fn down(&mut self, t: T, k: usize) -> u8 {
        self.ways.push(k);
        self.demand(kid(t, k))
    }

    /// The head form of `t` is needed.
    fn demand(&mut self, t: T) -> u8 {
        stack(self.a);
        match tag(t) {
            _ if is_atom(t) => return self.last(DO_RETURN, DO_FORCE),
            PROJ => {
                return if is_ready(kid(t, 0)) {
                    DO_FIELD
                } else {
                    self.down(t, 0)
                };
            }
            APP => {}
            _ => return self.node(t),
        }
        let (h, whole) = (kid(t, 0), self.ways.is_empty());
        if former(h) == CASES {
            self.at = 1 + rule::indices(self.g, text(h));
            let Block { stuck, recurs, .. } = *self.a.code.block();
            if self.at < len(t) {
                let on = kid(t, self.at);
                if !is_ready(on) {
                    return self.down(t, self.at);
                } else if !stuck && is_recursion(self.g, h) && !(whole && recurs && tag(on) == FVAR)
                {
                    return self.call(t, true);
                } else if !stuck && tag(on) == FVAR {
                    return DO_SWITCH;
                }
            }
        } else if is_function(h) {
            return self.call(t, false);
        } else if !is_atom(h) {
            return self.down(t, 0);
        } else if native::arity(self.g, h) == len(t) - 1 {
            if let Some(k) = (1..len(t)).find(|&k| !is_ready(kid(t, k))) {
                self.ways.push(k);
                let mut x = kid(t, k);
                while self.is_successor(x) && !is_ready(kid(x, 0)) {
                    self.ways.push(0);
                    x = kid(x, 0);
                    if !is_atom(x) && !self.is_successor(x) {
                        return self.shared(x).unwrap_or(DO_CALL);
                    }
                }
                return self.demand(x);
            } else if len(t) == 3 {
                return DO_OPERATE;
            }
        }
        self.parts(t).unwrap_or(self.last(DO_JUMP, DO_APPLY))
    }
}

pub fn plan(a: &mut Advice, g: &G, cx: T, state: T) -> u8 {
    let Block {
        site,
        steps,
        fuel,
        stuck,
        rests,
        ..
    } = *a.code.block();
    a.code.block().carried = 0;
    a.code.sites[site].size += 1;
    let (large, over) = (
        a.code.sites[site].size > LARGE,
        cut(a) || fuel == 0 || steps > LONG && !stuck && !rests,
    );
    let mut p = Plan {
        a,
        g,
        cx,
        state,
        ways: Vec::new(),
        at: 0,
        walked: 0,
    };
    let mut kind = if over && matches!(former(state), APP | PROJ) && top(state) != 0 {
        DO_TAIL
    } else {
        p.demand(state)
    };
    if kind == DO_SWITCH && large && !p.ways.is_empty() {
        // each case would get its own copy of all that waits for it
        p.ways.truncate(1);
        kind = p.shared(kid(state, p.ways[0])).unwrap_or(DO_CALL);
    }
    let ways = [p.at].into_iter().chain(p.ways.into_iter().rev()).collect();
    let it = a.code.block();
    (it.ways, it.steps, it.rests) = (
        ways,
        steps + u64::from(kind != DO_FORCE),
        matches!(kind, DO_THUNK | DO_COPY),
    );
    it.stuck &= kind != DO_APPLY;
    kind
}

pub fn goes_down(a: &mut Advice) -> bool {
    a.code.block().ways.len() > 1
}

pub fn way(a: &mut Advice) -> usize {
    a.code.block().ways.pop().unwrap_or(0)
}

pub fn is_outlined(kind: u8) -> bool {
    matches!(kind, DO_CALL | DO_THUNK | DO_TAIL)
}

/// The instruction's result is a head form.
pub fn forces(kind: u8, part: T, at: usize) -> bool {
    match kind {
        DO_THUNK => false,
        DO_COPY => eval::inert(kid(part, at)),
        DO_MAKE => is_built(part),
        _ => true,
    }
}

pub fn noted(a: &mut Advice, kind: u8, part: T) -> u64 {
    let Block {
        site,
        steps,
        carried,
        ..
    } = *a.code.block();
    match kind {
        DO_SWITCH => (site as u64) << 16 | steps.min(0xffff),
        DO_APPLY => {
            (
                a.code.sites.len() as u64,
                a.code.sites.push(Site::default()),
            )
                .0
        }
        DO_THUNK => (a.code.site(part, 0) as u64) << 2 | carried,
        _ => 0,
    }
}

// Entries.

#[inline(always)]
pub fn is_warm(a: &mut Advice, eager: bool, f: T, s: &Vec<T>) -> bool {
    a.code.entries += u64::from(eager);
    a.code.entries > WARM
        && eager
        && (is_closure(f) || tag(f) == LAM && top(f) == 0)
        && s.iter().fold(marks(f), |all, &v| all | marks(v)) == 0
}

pub fn is_hot(a: &mut Advice, f: T, args: usize) -> bool {
    let (site, mut t) = (a.code.site(f, args), kid(f, 0));
    let it = &mut a.code.sites[site];
    (it.cold, it.forced) = (it.cold + 1, it.forced + 1);
    if it.cold % HOT != 0
        || a.code.effort > a.spent
        || a.code.unshaped.contains(&word(t))
        || top(t) != 0
        || fixed(f) != 2
        || len(f) + args > 256
        || len(f) + args == 2
    {
        return false;
    }
    while is_closure(t) {
        t = kid(t, 0);
    }
    args > 0 || matches!(tag(t), APP | PROJ | LET | THE | CON | REC)
}

pub fn begin_entry(a: &mut Advice, f: T, args: usize) -> u64 {
    let (site, t) = (a.code.site(f, args), kid(f, 0));
    let head = if tag(t) == APP {
        former(kid(t, 0))
    } else {
        tag(t)
    };
    a.code.blocks.push(Block {
        site,
        enters: matches!(head, LAM | LAMP),
        recurs: head == CASES,
        ..Block::default()
    });
    site as u64
}

pub fn begin_branch(a: &mut Advice, switch: T, stuck: bool) {
    let note = aux(kid(switch, 2));
    a.code.blocks.push(Block {
        site: (note >> 16) as usize,
        steps: note & 0xffff,
        stuck,
        ..Block::default()
    });
}

/// Whether the block is worth keeping.
pub fn end_block(a: &mut Advice) -> bool {
    a.code.blocks.pop();
    !cut(a)
}

// Runs.

#[inline(always)]
pub fn ran(a: &mut Advice, registers: usize) {
    tick(a, registers as u64 / 4 + 1);
}

/// Not if this is the state of the block that is being made, which has come to be a constant.
#[inline(always)]
pub fn enters(a: &mut Advice, row: T) -> bool {
    a.code.sites[aux(row) as usize].forced += 1;
    a.code
        .blocks
        .last_mut()
        .is_none_or(|it| it.site != aux(row) as usize || std::mem::replace(&mut it.passed, true))
}

/// The call is the node `t` with these kids.
#[inline(always)]
pub fn is_remembered(a: &mut Advice, h: &Heap, site: u64, t: T, kids: &Vec<T>) -> bool {
    tick(a, 1) || a.code.recalls(h, site, t, kids, false, a.spent)
}

/// The work that no remembered call stands for.
#[inline(always)]
pub fn begin_call(a: &mut Advice) -> u64 {
    a.spent.wrapping_sub(a.code.covered)
}

/// Whether to remember it.
#[inline(always)]
pub fn end_call(a: &mut Advice, site: u64, began: u64) -> bool {
    let cost = begin_call(a).wrapping_sub(began);
    let worth = cost >= CHEAP && !cut(a) && a.code.keeps(site, cost >= DEAR, a.spent);
    a.code.covered += if worth { cost } else { 0 };
    worth
}

/// Whether a call in the last place is made as a node.
#[inline(always)]
pub fn pauses(a: &mut Advice, h: &Heap, site: u64, t: T, kids: &Vec<T>) -> bool {
    cut(a) || a.code.recalls(h, site, t, kids, true, a.spent) || a.code.keeps(site, false, a.spent)
}

/// A thunk is forced at once, as a trial, if most of its like were forced later (ever fewer are still left, to tell);
/// an argument of a recursion also if that is cheap, so that no chain grows in it. The answer is for `end_bet`, or 0.
#[inline(always)]
pub fn begin_bet(a: &mut Advice, note: u64, regs: &Vec<T>) -> u64 {
    let it = &mut a.code.sites[note as usize >> 2];
    it.met += 1;
    let needed = it.made >= 16 && 4 * it.forced >= 3 * it.made;
    let work = match it.met < it.next {
        false if note & 2 != 0 && regs.iter().all(|&v| top(v) == 0) => u64::MAX,
        false if needed && (note & 3 != 0 || it.met < it.made.saturating_pow(3) / 64) => BET,
        false if !needed && note & 3 != 0 && it.lost < 6 => {
            GUESS << if it.met == it.next { 2 * it.lost } else { 0 }
        }
        _ => {
            it.made += 1;
            return 0;
        }
    };
    a.code.bets += 1;
    begin_trial(a, work).max(1)
}

/// Whether the head form stands for the thunk.
#[inline(always)]
pub fn end_bet(a: &mut Advice, note: u64, outer: u64, r: T) -> bool {
    a.code.bets -= 1;
    let won = end_trial(a, outer)
        && (matches!(tag(r), NAT | CON | REC | BIG | TUPLE | CHAR | STR | FVAR)
            || former(r) == LAM);
    if !won && !cut(a) {
        let it = &mut a.code.sites[note as usize >> 2];
        it.lost = (it.lost + 1).min(20);
        it.next = it.met + (1 << (2 * it.lost));
    }
    won
}
