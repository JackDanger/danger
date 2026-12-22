// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Head forms: forcing what waits, one step of unfolding, and the eliminator's rule at constructors.

use crate::data::{ConInfo, any_node};
use crate::eval::{Args, Mode, Next, done, go};
use crate::globals::{ConId, DataId, DefId};
use crate::hash::Set;
use crate::limit::Limit;
use crate::machine::{KEPT, Machine, head_of};
use crate::native::arity;
use crate::term::{Name, Node, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// An eliminator's parameters, motives and methods: a text in its environment, or values.
#[derive(Clone, Copy)]
enum Shared<'h> {
    Text(Env, &'h [Tm]),
    Values(Run<'h>),
}

/// A call under way in a direct run, for which no object has been made. Its key lies on the stack.
#[derive(Clone, Copy)]
pub(crate) struct Activation {
    kind: Kind,
    aux: u32,
    flags: u64,
    from: usize,
    to: usize,
    began: u64,
}

/// The work from which a call's head form is remembered, and from which it is kept until the task ends.
const WORTH: [u64; 2] = [32, 2048];
/// Every 32 calls remembered in vain double the first, up to the second.
const IN_VAIN: u64 = 6 * 32;
/// In `heads`, above their count: such a call has been remembered.
const REMEMBERED: u64 = 2 * KEPT;
/// How many calls, each in the last place of the one before, may be remembered.
const AT_ONCE: usize = 8;
/// How many hypotheses are carried out one inside the other, before it is known that they are needed.
const UNROLLED: u32 = 1 << 17;
/// And how much work that may take at first.
const TRIAL: u64 = 1 << 13;

impl<'h> Machine<'h> {
    /// The head form. A literal stays as it is: `peel` takes a constructor off it.
    #[inline(always)]
    pub fn force(&mut self, v: Val) -> Val {
        let v = self.force_once(v);
        if v.stale() { self.force_again(v) } else { v }
    }

    fn force_again(&mut self, mut v: Val) -> Val {
        let mut turns = 0;
        while v.stale() {
            let new = self.peek_on(v, &mut turns);
            if new.stale() {
                return new;
            }
            v = self.force_once(new);
        }
        v
    }

    /// Solutions that come to each other on a face form a ring, so a long way through them is counted.
    #[inline(always)]
    fn one_more_turn(&mut self, turns: &mut u32) {
        match *turns {
            65536 => self.meter.tick_steps(1),
            _ => *turns += 1,
        }
    }

    /// Through the blanks that have been solved; nothing is unfolded. A long run of steps that count nothing is gone once.
    #[inline(always)]
    pub fn peek(&mut self, v: Val) -> Val {
        self.peek_on(v, &mut 0)
    }

    #[inline(always)]
    fn peek_on(&mut self, mut v: Val, turns: &mut u32) -> Val {
        let (mut from, mut run) = (v, 0);
        while v.stale() {
            let left = self.meter.left();
            let new = self.resolved(v);
            let free = self.meter.left() == left;
            if run > 2 && !(free && new != v && new.stale()) {
                self.blanks.ended.put([from.0], v.0);
            }
            if new == v {
                break;
            }
            (v, from, run) = if free {
                (new, from, 3.min(run + 1))
            } else {
                (new, new, 0)
            };
            if run == 2 {
                v = (Val(self.blanks.ended.get([from.0])).some()).unwrap_or(v);
            }
            self.one_more_turn(turns);
        }
        v
    }

    #[inline(always)]
    fn force_once(&mut self, v: Val) -> Val {
        if !v.waits() {
            return v;
        }
        let known = self.cell(v);
        if known != Val::NONE && !known.waits() {
            return known;
        }
        self.force_slow(v)
    }

    fn force_slow(&mut self, v: Val) -> Val {
        let lazily = self.lazily && (v.flags() & OPEN != 0 || !self.keeps_folded);
        if lazily && !self.by_turns {
            return self.force_by_turns(v);
        }
        let mode = if lazily { Mode::Eager } else { Mode::Direct };
        let form = self.drive(mode, |_| done(v));
        assert!(!form.waits());
        form
    }

    /// A lazy run meets each argument anew, so a long one takes turns with a direct run, which computes arguments first
    /// and remembers calls.
    #[inline(never)]
    fn force_by_turns(&mut self, v: Val) -> Val {
        let (mut work, mut needed) = (TRIAL, 0);
        loop {
            for lazily in [true, false] {
                self.meter.unpaid = 0;
                let run = self.trial(work, |m| {
                    (m.lazily, m.by_turns) = (lazily, true);
                    m.force_slow(v)
                });
                if let Some(form) = run {
                    return form;
                }
                if lazily {
                    needed = self.meter.unpaid;
                }
            }
            // (what a lazy run asks for is needed, so no turn is taken that cannot pay the charge that ended this one)
            work = work.saturating_mul(4);
            if work < needed && needed < self.meter.left().saturating_sub(work) {
                work += needed;
            } else if work < needed && self.meter.has_only_the_limit() {
                self.need.felt = self.need.felt.or(Some(Limit::Steps));
            }
        }
    }

    /// The head form by a direct run, if that takes no more than `work`.
    pub fn force_directly(&mut self, v: Val, work: u64) -> Option<Val> {
        self.trial(work, |m| {
            m.lazily = false;
            m.force(v)
        })
    }

    /// The head form of a term's value.
    #[inline(always)]
    pub(crate) fn head(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
        match self.terms.var(t) {
            Some(x) if self.get(env, x).as_unmade().is_none() => self.force(self.get(env, x)),
            _ => self.head_slow(env, t, mode),
        }
    }

    #[inline(never)]
    fn head_slow(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
        self.meter.probe();
        if let Some(n) = self.terms.nat(t) {
            return Val::nat(n);
        }
        if mode != Mode::Direct {
            return self.drive_text(env, t, mode);
        }
        if let Some((f, args)) = self.terms.app(t)
            && let Some((d, ls)) = self.terms.def(f)
            && let row = self.def_row(d)
            && row.op != 0
            && args.len() == arity(row.op)
        {
            self.meter.probe();
            let (mark, lv) = (self.sp, self.lenv_of(env.lv, f, ls));
            let v = self.direct_op(d, &row, lv, Run::EMPTY, &Args::Terms(env, args));
            self.sp = mark;
            return self.force(v);
        }
        match self.terms.var(t) {
            Some(x) => self.head_unmade(env, x, mode),
            None => self.drive_text(env, t, mode),
        }
    }

    #[inline(never)]
    fn drive_text(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
        self.drive(mode, |_| go(env, t))
    }

    #[inline(never)]
    fn head_unmade(&mut self, env: Env, x: u32, mode: Mode) -> Val {
        self.meter.probe();
        let v = match self.get(env, x).as_unmade() {
            Some((at, ARGUMENT)) => match self.put_off(at.payload()) {
                Ok(v) => self.force(v),
                Err((outer, t)) => {
                    let v = self.head(outer, t, mode);
                    self.settle_argument(at.payload(), v);
                    v
                }
            },
            _ => self.drive(mode, |m| m.recur(env, x, Args::NONE)),
        };
        self.slot(env.top - 1 - x as usize).set(v.0);
        v
    }

    /// What is not in the last place: a function that awaits further arguments.
    pub(crate) fn inner(&mut self, mode: Mode, start: impl FnOnce(&mut Self) -> Next) -> Val {
        self.meter.probe();
        if mode == Mode::Direct {
            return self.drive_to(mode, true, start);
        }
        let next = start(self);
        self.finish(next, mode)
    }

    /// Goes on until there is a head form, and gives it to all that waited for it.
    #[inline(always)]
    fn drive(&mut self, mode: Mode, start: impl FnOnce(&mut Self) -> Next) -> Val {
        self.drive_to(mode, false, start)
    }

    /// `function`: or a call that is short of arguments.
    #[inline(always)]
    fn drive_to(
        &mut self,
        mode: Mode,
        function: bool,
        start: impl FnOnce(&mut Self) -> Next,
    ) -> Val {
        self.meter.probe();
        // (what is broken off at depth is dear to leave)
        self.meter.toll(6);
        self.meter.enters();
        let (mark, cells, began) = (self.sp, self.pending.len(), self.meter.spent());
        let outer = (self.base, self.floor, self.outer_calls, self.older);
        (self.base, self.floor, self.outer_calls) = (mark, mark, self.calls.len());
        if self.older == 0 {
            self.older = self.heap_top();
        }
        let next = start(self);
        let v = self.drive_on(next, mode, function);
        let v = if v.stale() && !function {
            self.force_again(v)
        } else {
            v
        };
        if self.pending.len() > cells || self.calls.len() > self.outer_calls {
            self.hand_out(v, cells, began);
        }
        (
            self.sp,
            (self.base, self.floor, self.outer_calls, self.older),
        ) = (mark, outer);
        self.meter.leaves();
        v
    }

    fn drive_on(&mut self, mut next: Next, mode: Mode, function: bool) -> Val {
        self.meter.probe();
        let mut thunk = Val::NONE;
        loop {
            let mut v = self.finish(next, mode);
            // a thunk keeps the folded form, unless that is another thunk
            if thunk != Val::NONE {
                match v.tag() {
                    Tag::Cell => self.pending.push(thunk),
                    _ => self.set_cell(thunk, v),
                }
            }
            while v.waits() && self.cell(v) != Val::NONE {
                v = self.cell(v);
            }
            if !v.waits() || function && self.awaits_more(v) {
                return v;
            }
            self.sp = self.floor;
            thunk = Val::NONE;
            match self.kind(v) {
                // (whoever reads it later finds its calls folded)
                Kind::Thunk | Kind::Moved | Kind::Put
                    if v.flags() & OPEN != 0 || v.payload() < self.older || self.keeps_folded =>
                {
                    next = done(self.open_cell(v));
                    continue;
                }
                Kind::Coe | Kind::HCom | Kind::TCoe if self.lazily => {
                    next = done(self.step(v));
                    continue;
                }
                Kind::Thunk | Kind::Moved | Kind::Put => thunk = v,
                _ => self.pending.push(v),
            }
            next = self.compute(v, mode);
        }
    }

    /// Of what was under way from these places of `pending` and `calls` on: the innermost call, or cases.
    pub(crate) fn under_way(&self, [cells, calls]: [usize; 2]) -> Option<(Kind, u32)> {
        let call = |&v: &Val| Some((self.kind(v), self.aux(v))).filter(|it| it.0 == Kind::Call);
        let last = self.calls.get(calls..)?.last().map(|it| (it.kind, it.aux));
        last.or_else(|| self.pending.get(cells..)?.iter().rev().find_map(call))
    }

    /// The definition that was recurring when the limit of nesting was last met: the innermost call, or the body that holds
    /// the innermost cases.
    pub fn recurred_in(&mut self) -> Option<DefId> {
        let (kind, it) = self.recurring?;
        if kind == Kind::Call {
            return Some(DefId(it));
        }
        let holds = |m: &mut Self, d: DefId| {
            let (row, face, mut seen) = (m.def_row(d), m.face_of(d), Set::default());
            let body = m.open_body(row, face);
            body.is_some_and(|t| {
                !any_node(m.terms, t, &mut seen, |_| false) && seen.contains(&Tm(it))
            })
        };
        let mut all = Vec::from_iter(self.reads.bodies().map(DefId));
        all.retain(|&d| !self.is_an_axiom(d) && holds(self, d));
        all.into_iter().min_by_key(|&d| self.rank(d))
    }

    /// A definition that has been unfolded and whose body names `of`.
    pub fn unfolded_to(&mut self, of: DefId) -> Option<DefId> {
        let names = |m: &mut Self, d: DefId| {
            let (row, face, terms) = (m.def_row(d), m.face_of(d), m.terms);
            let it = |node: Node| matches!(node, Node::Def(d, _) if d == of);
            (m.open_body(row, face)).is_some_and(|t| any_node(terms, t, &mut Set::default(), it))
        };
        let mut all = Vec::from_iter(self.reads.bodies().map(DefId));
        all.retain(|&d| d != of && !self.is_an_axiom(d) && names(self, d));
        all.into_iter().min_by_key(|&d| self.rank(d))
    }

    pub(crate) fn awaits_more(&mut self, v: Val) -> bool {
        let header = self.header(v);
        let held = Lenv::of(self.part(v, 0)).held();
        header.kind() == Kind::Call
            && header.len() <= self.shaped(DefId(header.aux()), held).takes.into()
    }

    fn hand_out(&mut self, v: Val, cells: usize, began: u64) {
        let now = self.meter.spent();
        let (cost, (at, last)) = (now - began, self.last_kept);
        // of a nest of calls that end together not each is kept
        let keep = cost >= WORTH[1] && (now.saturating_sub(at) >= WORTH[1] / 2 || cost >= 2 * last);
        for k in cells..self.pending.len() {
            let it = self.pending[k];
            self.set_cell(it, v);
            if keep && k < cells + 2 * AT_ONCE {
                self.keep(it);
            }
        }
        self.pending.truncate(cells);
        for k in self.outer_calls..self.calls.len() {
            let it = self.calls[k];
            let head = head_of(it.kind, it.aux);
            let known = self.heads.get(head);
            if keep || now - it.began >= WORTH[0] << (known % KEPT / 32) {
                let unmet = (known % KEPT + 1).min(IN_VAIN);
                self.heads.put(head, known & KEPT | REMEMBERED | unmet);
                let key = self.between(it.from, it.to).iter();
                let key = self.make(it.kind, it.kind.tag(), it.aux, it.flags, key);
                self.set_cell(key, v);
                if keep {
                    self.keep(key);
                }
            }
        }
        self.calls.truncate(self.outer_calls);
        if keep {
            self.last_kept = (now, cost);
        }
    }

    /// A call in the last place of a direct run, whose key has been pushed from `from` on: what it came to if that
    /// was kept, else where the key lies now.
    #[inline(always)]
    pub(crate) fn begin_call(
        &mut self,
        kind: Kind,
        aux: u32,
        flags: u64,
        from: usize,
    ) -> Result<usize, Val> {
        let head = self.heads.get(head_of(kind, aux));
        let dear = head % KEPT == IN_VAIN;
        if head & if dear { KEPT } else { KEPT | REMEMBERED } != 0 {
            let known = self.result_of(kind, aux, self.pushed(from), dear);
            if known != Val::NONE {
                self.heads
                    .put(head_of(kind, aux), head & (KEPT | REMEMBERED));
                return Err(known);
            }
        }
        let floor = self.floor;
        if floor < from {
            let key = self.pushed(from);
            self.sp = floor;
            key.iter().for_each(|v| self.push(v));
        }
        if self.calls.len() < self.outer_calls + AT_ONCE {
            let (to, began) = (self.sp, self.meter.spent());
            self.calls.push(Activation {
                kind,
                aux,
                flags,
                from: floor,
                to,
                began,
            });
            self.floor = to;
        }
        Ok(floor)
    }

    /// What waits, taken further: by one unfolding if `mode` is `Folded`.
    #[inline(always)]
    fn compute(&mut self, v: Val, mode: Mode) -> Next {
        match self.kind(v) {
            Kind::Call => self.unfold(v, mode),
            Kind::Op => self.operate(v, mode),
            Kind::Thunk => {
                let (env, t) = self.enter(v);
                go(env, t)
            }
            Kind::Moved | Kind::Coe | Kind::HCom | Kind::TCoe => done(self.force_cube(v)),
            Kind::Put => {
                self.meter.probe();
                self.tick();
                let (on, parts) = (self.part(v, 0), self.parts(v));
                let on = if mode == Mode::Folded {
                    self.open(on)
                } else {
                    self.force(on)
                };
                match self.aux(v).checked_sub(1) {
                    Some(label) => done(self.proj(on, Name(label))),
                    None => self.apply(on, Args::Values(parts.from(1)), mode),
                }
            }
            kind => {
                self.meter.probe();
                self.tick();
                let on = self.part(v, 0);
                let on = match mode {
                    Mode::Folded if on.waits() => self.step(on),
                    Mode::Direct if kind == Kind::App => on,
                    _ => self.force(on),
                };
                self.replay_next(v, on, mode)
            }
        }
    }

    /// What has not been made for the variable `x`, at arguments, in a direct run.
    #[inline(always)]
    pub(crate) fn recur(&mut self, env: Env, x: u32, args: Args<'h>) -> Next {
        let (cases, sort) = self.get(env, x).as_unmade().expect("not made");
        if sort == ARGUMENT {
            return match self.put_off(cases.payload()) {
                // (nobody reads the slot again if its frame is this drive's own)
                Err((outer, t)) if args.len() == 0 && cases.payload() >= self.base => go(outer, t),
                _ => {
                    let f = self.fetch(env, x);
                    self.apply(f, args, Mode::Direct)
                }
            };
        }
        if sort == CASES {
            let outer = Env {
                top: env.top - 1 - x as usize,
                ..env
            };
            return self.elim_text(outer, Tm(cases.payload() as u32), args, Mode::Direct);
        }
        let on = self.force(self.get(env, x + 1));
        self.elim_on(sort, cases, Run::EMPTY, on, args, Mode::Direct)
    }

    /// The value that a thunk stands for, folded; any other value as it is.
    #[inline(always)]
    pub fn open(&mut self, v: Val) -> Val {
        let v = if v.tag() == Tag::Cell {
            self.open_cell(v)
        } else {
            v
        };
        if v.stale() { self.open_again(v) } else { v }
    }

    fn open_again(&mut self, mut v: Val) -> Val {
        let mut turns = 0;
        while v.stale() {
            let new = self.peek_on(v, &mut turns);
            if new.stale() {
                return new;
            }
            v = if new.tag() == Tag::Cell {
                self.open_cell(new)
            } else {
                new
            };
        }
        v
    }

    pub(crate) fn open_cell(&mut self, mut v: Val) -> Val {
        self.meter.probe();
        let (mark, first) = (self.sp, self.pending.len());
        while v.tag() == Tag::Cell && matches!(self.kind(v), Kind::Thunk | Kind::Moved | Kind::Put)
        {
            let known = self.cell(v);
            if known != Val::NONE && known.tag() != Tag::Cell {
                v = known;
                break;
            }
            self.pending.push(v);
            v = if known == Val::NONE {
                let next = self.compute(v, Mode::Folded);
                self.finish(next, Mode::Folded)
            } else {
                known
            };
            self.sp = mark;
        }
        (first..self.pending.len()).for_each(|k| self.set_cell(self.pending[k], v));
        self.pending.truncate(first);
        v
    }

    /// What an evaluation gives, if it takes no more than so much work. What was finished on the way stays in its cells.
    pub(crate) fn trial<T>(&mut self, work: u64, what: impl FnOnce(&mut Self) -> T) -> Option<T> {
        self.shallow_trial((work, u32::MAX), what).ok()
    }

    /// The same, which also ends where it nests so deep. Err: whether it ended there.
    pub(crate) fn shallow_trial<T>(
        &mut self,
        (work, deep): (u64, u32),
        what: impl FnOnce(&mut Self) -> T,
    ) -> Result<T, bool> {
        let frames = (
            self.sp,
            self.base,
            self.floor,
            self.outer_calls,
            self.unrolling,
            self.conv.grounding,
            self.older,
        );
        let (cells, calls, trial) = (
            self.pending.len(),
            self.calls.len(),
            self.meter.set_aside(work),
        );
        let (how, reading) = ((self.lazily, self.by_turns), self.reading.mark());
        let ring = self.ring_mark();
        let meter = self.meter.mark();
        let most = self.meter.nests_no_more_than(deep);
        let lowered = (meter.1 / 3).saturating_add(deep) < most;
        let forms = catch_unwind(AssertUnwindSafe(|| what(self)));
        (self.lazily, self.by_turns) = how;
        self.meter.take_back(trial);
        self.meter.nests_at_most(most);
        let ends_it = |limit: &Limit| match limit {
            Limit::Steps => trial != 0,
            Limit::Nesting => lowered,
            _ => false,
        };
        match forms {
            Err(payload) if !payload.downcast_ref().is_some_and(ends_it) => resume_unwind(payload),
            Err(payload) => {
                (
                    self.sp,
                    self.base,
                    self.floor,
                    self.outer_calls,
                    self.unrolling,
                    self.conv.grounding,
                    self.older,
                ) = frames;
                self.pending.truncate(cells);
                self.calls.truncate(calls);
                self.reading.stopped(reading);
                self.ring_back_to(ring);
                self.meter.back_to((self.meter.mark().0, meter.1));
                self.meter.look();
                Err(payload.downcast_ref() == Some(&Limit::Nesting))
            }
            Ok(forms) => Ok(forms),
        }
    }

    /// A cell that stands for a value which no one has asked for yet.
    pub fn is_put_off(&self, cell: Val) -> bool {
        matches!(self.kind(cell), Kind::Thunk | Kind::Put) && self.cell(cell) == Val::NONE
    }

    /// A value that waits has been taken further.
    pub fn was_asked(&self, v: Val) -> bool {
        self.cell(v) != Val::NONE || v.tag() != Tag::Cell && self.stepped(v).get() != 0
    }

    /// What it has been taken to: as a whole, and by one step.
    pub fn taken_to(&self, v: Val) -> [Val; 2] {
        match v.tag() {
            Tag::Cell => [self.cell(v), Val::NONE],
            _ => [self.cell(v), Val(self.stepped(v).get())],
        }
    }

    /// What a thunk's text gives, which may be put off in its turn; any other value opened.
    pub fn uncover(&mut self, v: Val) -> Val {
        if v.tag() != Tag::Cell || self.kind(v) != Kind::Thunk {
            return self.open(v);
        }
        if self.cell(v) == Val::NONE {
            let mark = self.sp;
            let (env, t) = self.enter(v);
            let value = self.eval(env, t);
            self.sp = mark;
            self.set_cell(v, value);
        }
        self.cell(v)
    }

    /// One step toward the head form of a value that waits.
    pub fn step(&mut self, v: Val) -> Val {
        self.meter.probe();
        match self.kind(v) {
            Kind::Thunk | Kind::Moved | Kind::Put => return self.open(v),
            Kind::Coe | Kind::HCom | Kind::TCoe => {
                if self.cell(v) == Val::NONE {
                    let mark = self.sp;
                    let next = self.force_cube(v);
                    self.sp = mark;
                    self.set_cell(v, next);
                }
                return self.cell(v);
            }
            _ => {}
        }
        if self.stepped(v).get() != Val::NONE.0 {
            return self.peek(Val(self.stepped(v).get()));
        }
        let mark = self.sp;
        let next = self.compute(v, Mode::Folded);
        let next = self.finish(next, self.folding());
        self.sp = mark;
        self.stepped(v).set(next.0);
        next
    }

    /// A tactic follows a recursion to its end, so hypotheses at arguments are carried out once.
    fn folding(&self) -> Mode {
        match self.keeps_folded {
            true => Mode::Unrolled,
            false => Mode::Folded,
        }
    }

    /// The elimination `frame`, made on `on` in place of its part 0.
    pub fn replay(&mut self, frame: Val, on: Val) -> Val {
        let mark = self.sp;
        let next = self.replay_next(frame, on, Mode::Folded);
        let v = self.finish(next, self.folding());
        self.sp = mark;
        v
    }

    #[inline(always)]
    fn replay_next(&mut self, frame: Val, on: Val, mode: Mode) -> Next {
        let (header, parts) = (self.header(frame), self.words_of(frame));
        match header.kind() {
            Kind::App => self.apply(on, Args::Values(parts.from(1)), mode),
            Kind::Proj => done(self.proj(on, Name(header.aux()))),
            Kind::Elim => self.elim_on(
                header.aux(),
                parts.get(1),
                parts.from(2),
                on,
                Args::NONE,
                mode,
            ),
            _ => done(self.replay_cube(frame, on)),
        }
    }

    pub fn con(&mut self, c: ConId, fields: Run<'h>) -> Val {
        if let Some(numeral) = self.fold(c, fields) {
            return numeral;
        }
        if self.keeps_folded
            && let Some(literal) = self.fold_computed(c, fields)
        {
            return literal;
        }
        match fields.is_empty() {
            true => Val::con0(c.0),
            false => self.mk(Kind::Con, c.0, fields.iter()),
        }
    }

    /// The constructor and the fields of a head form, a literal too.
    #[inline(always)]
    pub fn as_con(&mut self, v: Val) -> Option<(ConId, Run<'h>)> {
        match v.tag() {
            Tag::Con0 => Some((ConId(v.payload() as u32), Run::EMPTY)),
            Tag::Con => Some((ConId(self.aux(v)), self.parts(v))),
            Tag::Imm if v.payload() & 15 != Imm::Char as usize => None,
            Tag::Nat | Tag::Lit | Tag::Imm => Some(self.peel(v)),
            _ => None,
        }
    }

    /// The declaration and levels of a `Cases` or an `ElimPart`, and its arguments as an `ElimPart` of this sort.
    pub fn elim_part(&mut self, cases: Val, sort: Option<u32>) -> Val {
        let (cases, mark) = (self.open(cases), self.sp);
        let part = if self.kind(cases) == Kind::Cases {
            let (env, t) = self.enter(cases);
            let Node::App(e, shared) = self.terms.node(t) else {
                unreachable!()
            };
            let e = self.eval(env, e);
            let next = self.apply(e, Args::Terms(env, shared), Mode::Folded);
            self.finish(next, Mode::Folded)
        } else {
            cases
        };
        self.sp = mark;
        self.assert_kind(part, |it| it == Kind::ElimPart);
        let (parts, Some(sort)) = (self.parts(part), sort) else {
            return part;
        };
        let front = [parts.get(0), Val::nat(sort.into())];
        let all = front.into_iter().chain(parts.from(2).iter());
        self.make(
            Kind::ElimPart,
            Tag::Lam,
            self.aux(part),
            part.flags() & (SYM | META),
            all,
        )
    }

    /// Of an `ElimPart` that was made for a hypothesis under `keeps_folded`: the `Cases` of which it came. Else the value itself.
    pub fn cases_as_written(&self, cases: Val) -> Val {
        let part = (self.kind(cases) == Kind::ElimPart).then(|| self.by_its_arguments(cases));
        part.and_then(|it| Val(self.closed_values.get(it)).some())
            .unwrap_or(cases)
    }

    /// A key for an `ElimPart` of any sort. (After a collision the kernel would refuse what a tactic has made of it.)
    fn by_its_arguments(&self, part: Val) -> [u64; 2] {
        let words = self.parts(part).from(2).iter();
        let mix = |h: u64, it: Val| (h.rotate_left(23) ^ it.0).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let hash = words.fold(self.part(part, 0).0, mix);
        [hash | 1, 4 << 32 | u64::from(self.aux(part))]
    }

    /// The eliminator of this sort at all its arguments.
    pub fn elim(&mut self, sort: u32, cases: Val, indices: Run<'h>, on: Val) -> Val {
        let (cases, mark) = (self.open(cases), self.sp);
        let next = self.elim_on(sort, cases, indices, on, Args::NONE, Mode::Folded);
        let v = self.finish(next, Mode::Folded);
        self.sp = mark;
        v
    }

    pub(crate) fn elim_on(
        &mut self,
        sort: u32,
        cases: Val,
        indices: Run<'h>,
        on: Val,
        mut rest: Args<'h>,
        mode: Mode,
    ) -> Next {
        let on = self.open(on);
        let Some((c, fields)) = self.as_con(on) else {
            let v = match on.neutral() {
                true => self.mk_frame(
                    Kind::Elim,
                    sort,
                    on,
                    [cases].into_iter().chain(indices.iter()),
                ),
                false => self.elim_cube(sort, cases, indices, on),
            };
            return self.apply(v, rest, mode);
        };
        if self.kind(cases) == Kind::Cases {
            let row = self.con_row(c);
            if mode == Mode::Direct && row.takes as usize > fields.len() {
                let from = self.sp;
                self.frame(Lenv::NONE, [cases, on]);
                let strict = if rest.len() > 0 && self.ends(on) {
                    self.forced_by_cases(cases, rest.len())
                } else {
                    0
                };
                self.push_unrolled(rest, strict);
                match self.begin_call(Kind::Memo, self.aux(cases), 0, from) {
                    Ok(from) => rest = Args::Values(self.pushed(from + 2)),
                    Err(known) => return done(known),
                }
            }
            let (env, t) = self.enter(cases);
            let (_, shared) = self.terms.app(t).expect("cases");
            return self.iota(Shared::Text(env, shared), t, cases, c, fields, rest, mode);
        }
        self.assert_kind(cases, |it| it == Kind::ElimPart);
        self.iota(
            Shared::Values(self.parts(cases).from(2)),
            Tm(0),
            cases,
            c,
            fields,
            rest,
            mode,
        )
    }

    /// Is it a numeral, or a short run of constructors of one field that is seen to end?
    fn ends(&self, on: Val) -> bool {
        let below =
            |&v: &Val| (v.tag() == Tag::Con && self.header(v).len() == 1).then(|| self.part(v, 0));
        let last = std::iter::successors(Some(on), below).take(64).last();
        last.is_some_and(|v| matches!(v.tag(), Tag::Nat | Tag::Con0))
    }

    /// Arguments of a recursion. One that applies a hypothesis would, as a thunk, be a new key at each call.
    fn push_unrolled(&mut self, args: Args<'h>, mut strict: u32) {
        let Args::Terms(env, ts) = args else {
            return self.push_args(args);
        };
        for &t in ts {
            let v = match strict & 1 {
                1 => self.strictly(env, t),
                _ => self.unrolled(env, t).unwrap_or_else(|| self.later(env, t)),
            };
            self.push(v);
            strict >>= 1;
        }
    }

    /// If `t` applies a hypothesis, and a trial is due and ends: its value, with calls folded.
    pub(crate) fn unrolled(&mut self, env: Env, t: Tm) -> Option<Val> {
        let (f, args) = self.terms.app(t)?;
        let x = self.terms.var(f)?;
        let (cases, sort) = self.get(env, x).as_unmade()?;
        if sort >= ARGUMENT || self.unrolling == UNROLLED {
            return None;
        }
        // (a tactic is to meet the call that the hypothesis takes apart)
        if self.keeps_folded && self.to_call(self.get(env, x + 1)).waits() {
            return None;
        }
        if self.unrolling == 0 {
            // trials take no more than four times the other work, and one that fails doubles the next
            let (began, (spent, failed)) = (self.meter.spent(), self.unrolled);
            let work = TRIAL << failed.min(40);
            if spent + work > 4 * (began.saturating_sub(spent) + TRIAL) {
                return None;
            }
            let value = self.trial(work, |m| m.unroll(env, x, cases, sort, args));
            self.unrolled = (
                spent + self.meter.spent() - began,
                failed + u32::from(value.is_none()),
            );
            return value;
        }
        Some(self.unroll(env, x, cases, sort, args))
    }

    fn unroll(&mut self, env: Env, x: u32, cases: Val, sort: u32, args: &'h [Tm]) -> Val {
        self.meter.probe();
        self.unrolling += 1;
        let (on, mark) = (self.force(self.get(env, x + 1)), self.sp);
        self.frame(Lenv::NONE, [cases, on]);
        self.push_unrolled(Args::Terms(env, args), 0);
        let key = self.mk(Kind::Unrolled, 0, self.pushed(mark).iter());
        if self.cell(key) == Val::NONE {
            let rest = Args::Values(self.pushed(mark + 2));
            let next = self.elim_on(sort, cases, Run::EMPTY, on, rest, Mode::Unrolled);
            let v = self.finish(next, Mode::Unrolled);
            self.set_cell(key, v);
        }
        self.sp = mark;
        self.unrolling -= 1;
        self.cell(key)
    }

    /// `head` is an eliminator at its shared arguments.
    pub(crate) fn elim_text(&mut self, env: Env, head: Tm, args: Args<'h>, mode: Mode) -> Next {
        let (sort, indices, shared) = self.terms.cases(head).expect("cases");
        let (inner, texts) = match args {
            Args::Terms(inner, texts) if texts.len() > indices => (inner, texts),
            _ => {
                let cases = self.close(Kind::Cases, env, head);
                return self.apply(cases, args, mode);
            }
        };
        let on = match mode {
            Mode::Folded | Mode::Unrolled => self.principal(inner, texts[indices]),
            _ => self.head(inner, texts[indices], mode),
        };
        let (on, rest) = (self.open(on), args.split(indices + 1).1);
        if matches!(on.tag(), Tag::Con0 | Tag::Con | Tag::Nat) {
            let (c, fields) = self.as_con(on).expect("a constructor");
            let here = self.on_top(env, head);
            return self.iota(
                Shared::Text(here, shared),
                head,
                Val::NONE,
                c,
                fields,
                rest,
                mode,
            );
        }
        let cases = self.close(Kind::Cases, env, head);
        let indices = self.values(args.split(indices).0);
        self.elim_on(sort, cases, indices, on, rest, mode)
    }

    /// The method of constructor `c` at its fields and hypotheses. `cases` is `NONE` until it is made from `text`.
    #[allow(clippy::too_many_arguments)]
    fn iota(
        &mut self,
        shared: Shared<'h>,
        text: Tm,
        mut cases: Val,
        c: ConId,
        fields: Run<'h>,
        rest: Args<'h>,
        mode: Mode,
    ) -> Next {
        let row = self.con_row(c);
        let takes = row.takes as usize;
        let info = || &self.data(row.data).info().cons[row.at as usize];
        let text_of = match shared {
            Shared::Text(env, shared) => Ok((env, shared[row.method as usize])),
            Shared::Values(shared) => Err(shared.get(row.method as usize)),
        };
        let (env, f, lams, inner) = match text_of.map(|(env, f)| (env, f, self.terms.lams(f))) {
            Ok((env, f, (lams, inner))) if lams as usize >= takes => (env, f, lams, inner),
            other => {
                let info = info();
                let f = other.map_or_else(
                    |f| f,
                    |(env, f, _)| {
                        if cases == Val::NONE && takes > fields.len() {
                            cases = self.close(Kind::Cases, env, text);
                        }
                        self.eval(env, f)
                    },
                );
                let from = self.sp;
                self.push_fields(cases, row.data, info, fields);
                let all = Args::Values(self.pushed(from));
                if rest.len() == 0 {
                    return self.apply(f, all, mode);
                }
                let f = self.inner(mode, |m| m.apply(f, all, mode));
                return self.apply(f, rest, mode);
            }
        };
        // The method's λs take the fields in this frame. A hypothesis is made when it is used.
        let mut left = lams - row.takes;
        if takes == fields.len() {
            fields.iter().for_each(|v| self.push(v));
        } else {
            let (mask, info) = (self.terms.mask(inner), row.plain.ok_or_else(info));
            left = lams;
            for (k, field) in fields.iter().enumerate() {
                self.push(field);
                left -= 1;
                if info.map_or_else(
                    |info| info.recs[k].is_some(),
                    |recs| recs >> k.min(31) & 1 == 1 && (k < 31 || self.recurs_at(row, k)),
                ) {
                    left -= 1;
                    let mut hypothesis = Val::NONE;
                    if mask >> left.min(63) & 1 == 1 {
                        if cases == Val::NONE {
                            cases = self.close(Kind::Cases, env, text);
                        }
                        hypothesis = match info {
                            Ok(_) => Val::unmade(cases, row.sort),
                            _ => self.hypothesis(
                                cases,
                                row.data,
                                &self.data(row.data).info().cons[row.at as usize],
                                fields,
                                k,
                            ),
                        };
                    }
                    self.push(hypothesis);
                }
            }
        }
        let env = Env {
            top: self.sp,
            ..env
        };
        if left == 0 && rest.len() == 0 {
            return go(env, inner);
        }
        let mut f = f;
        for _ in 0..takes {
            let Node::Lam(_, body) = self.terms.node(f) else {
                unreachable!()
            };
            f = body;
        }
        self.beta(env, f, rest, mode)
    }

    /// Pushes the fields, each recursive one followed by its hypothesis.
    pub fn push_fields(&mut self, cases: Val, d: DataId, info: &'h ConInfo, fields: Run<'h>) {
        for (k, field) in fields.iter().enumerate() {
            self.push(field);
            if info.recs[k].is_some() {
                let hypothesis = self.hypothesis(cases, d, info, fields, k);
                self.push(hypothesis);
            }
        }
    }

    /// The eliminator at the recursive field `k`, put off.
    #[inline(never)]
    fn hypothesis(
        &mut self,
        cases: Val,
        d: DataId,
        info: &'h ConInfo,
        fields: Run<'h>,
        k: usize,
    ) -> Val {
        let rec = info.recs[k].as_ref().expect("a recursive field");
        if rec.doms == 0 && rec.indices.is_empty() {
            return self.mk_frame(Kind::Elim, rec.sort, fields.get(k), [cases]);
        }
        let (data, mark) = (self.data(d), self.sp);
        let part = self.elim_part(cases, None);
        if self.keeps_folded && rec.doms > 0 && self.kind(cases) == Kind::Cases {
            self.closed_values.put(self.by_its_arguments(part), cases.0);
        }
        let lv = Lenv::of(self.part(part, 0));
        self.frame(lv, self.parts(part).from(2).to(data.params.len()).iter());
        for sort in 0..data.sorts.len() * usize::from(rec.doms > 0) {
            let other = self.elim_part(part, Some(sort as u32));
            self.push(other);
        }
        let env = self.frame(lv, fields.iter());
        let v = if rec.doms > 0 {
            self.eval(env, rec.hypothesis)
        } else {
            let indices = self.values(Args::Terms(env, &rec.indices));
            self.mk_frame(
                Kind::Elim,
                rec.sort,
                fields.get(k),
                [cases].into_iter().chain(indices.iter()),
            )
        };
        self.sp = mark;
        v
    }
}
