// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Head forms: forcing what waits, one step of unfolding, and the eliminator's rule at constructors.

use crate::data::ConInfo;
use crate::eval::{Args, Mode, Next, done, go};
use crate::globals::{ConId, DataId};
use crate::limit::Limit;
use crate::machine::Machine;
use crate::shape::APPLIES;
use crate::term::{Name, Node, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// An eliminator's parameters, motives and methods: a text in its environment, or values.
#[derive(Clone, Copy)]
enum Shared<'h> {
    Text(Env, &'h [Tm]),
    Values(Run<'h>),
}

/// How many hypotheses are carried out one inside the other, before it is known that they are needed.
const UNROLLED: u32 = 1 << 17;
/// And how much work that may take at first.
const TRIAL: u64 = 1 << 13;

impl<'h> Machine<'h> {
    /// The head form. A literal stays as it is: `peel` takes a constructor off it.
    #[inline(always)]
    pub fn force(&mut self, v: Val) -> Val {
        if !v.waits() {
            return v;
        }
        let known = self.cell(v);
        if known != Val::NONE && !known.waits() {
            return known;
        }
        let form = self.execute(v);
        assert!(!form.waits());
        form
    }

    /// The head form of a term's value.
    pub(crate) fn head(&mut self, env: Env, t: Tm) -> Val {
        self.meter.probe();
        let mark = self.sp;
        let v = self.run(env, t, Mode::Eager);
        self.sp = mark;
        self.force(v)
    }

    /// What waits, taken further: by one unfolding if `mode` is `Folded`.
    #[inline(always)]
    pub(crate) fn compute(&mut self, v: Val, mode: Mode) -> Next {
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
                    None => self.apply_now(on, Args::Values(parts.from(1)), mode),
                }
            }
            _ => {
                self.meter.probe();
                self.tick();
                let on = self.part(v, 0);
                let on = match mode {
                    Mode::Folded if on.waits() => self.step(on),
                    _ => self.force(on),
                };
                self.replay_next(v, on, mode)
            }
        }
    }

    /// The value that a thunk stands for, folded; any other value as it is.
    #[inline(always)]
    pub fn open(&mut self, v: Val) -> Val {
        if v.tag() == Tag::Cell {
            self.open_cell(v)
        } else {
            v
        }
    }

    fn open_cell(&mut self, mut v: Val) -> Val {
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
                self.meter.tick(u64::from(self.pending.len() > first + 16));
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
        let before = (self.sp, self.unrolling, self.r, self.conv.grounding);
        let (cells, trial) = (self.pending.len(), self.meter.set_aside(work));
        let forms = catch_unwind(AssertUnwindSafe(|| what(self)));
        let cut = self.meter.take_back(trial);
        let ends_it = |limit: &Limit| cut && *limit == Limit::Steps;
        match forms {
            Err(payload) if !payload.downcast_ref().is_some_and(ends_it) => resume_unwind(payload),
            Err(_) => {
                (self.sp, self.unrolling, self.r, self.conv.grounding) = before;
                self.pending.truncate(cells);
                None
            }
            Ok(value) => Some(value),
        }
    }

    /// A cell that stands for a value which no one has asked for yet.
    pub(crate) fn is_put_off(&self, cell: Val) -> bool {
        matches!(self.kind(cell), Kind::Thunk | Kind::Put) && self.cell(cell) == Val::NONE
    }

    /// What a thunk's text gives, which may be put off in its turn; any other value opened.
    pub(crate) fn uncover(&mut self, v: Val) -> Val {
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
            return Val(self.stepped(v).get());
        }
        let mark = self.sp;
        let next = self.compute(v, Mode::Folded);
        let next = self.finish(next, Mode::Folded);
        self.sp = mark;
        kept(v.flags(), next);
        #[cfg(antt_lower_at_once)]
        self.audit(v, crate::held::Held::NONE, next);
        self.stepped(v).set(next.0);
        next
    }

    /// The elimination `frame`, made on `on` in place of its part 0.
    pub fn replay(&mut self, frame: Val, on: Val) -> Val {
        let mark = self.sp;
        let next = self.replay_next(frame, on, Mode::Folded);
        let v = self.finish(next, Mode::Folded);
        self.sp = mark;
        v
    }

    #[inline(always)]
    fn replay_next(&mut self, frame: Val, on: Val, mode: Mode) -> Next {
        let (header, parts) = (self.header(frame), self.parts(frame));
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
            Tag::Nat | Tag::Lit | Tag::Imm => Some(self.peel(v)),
            _ => None,
        }
    }

    /// The declaration and levels of a `Cases` or an `ElimPart`, and its arguments as an `ElimPart` of this sort.
    pub fn elim_part(&mut self, cases: Val, sort: Option<u32>) -> Val {
        let mark = self.sp;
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
        let (parts, Some(sort)) = (self.parts(part), sort) else {
            return part;
        };
        let front = [parts.get(0), Val::nat(sort.into())];
        let all = front.into_iter().chain(parts.from(2).iter());
        self.make(
            Kind::ElimPart,
            Tag::Lam,
            self.aux(part),
            part.flags() & SYM,
            all,
        )
    }

    /// The eliminator of this sort at all its arguments.
    pub fn elim(&mut self, sort: u32, cases: Val, indices: Run<'h>, on: Val) -> Val {
        let mark = self.sp;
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
        rest: Args<'h>,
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
            let (env, t) = self.enter(cases);
            let (_, shared) = self.terms.app(t).expect("cases");
            return self.iota(Shared::Text(env, shared), t, cases, c, fields, rest, mode);
        }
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
    pub(crate) fn ends(&self, on: Val) -> bool {
        let below =
            |&v: &Val| (v.tag() == Tag::Con && self.header(v).len() == 1).then(|| self.part(v, 0));
        let last = std::iter::successors(Some(on), below).take(64).last();
        last.is_some_and(|v| matches!(v.tag(), Tag::Nat | Tag::Con0))
    }

    /// If `x` is a hypothesis whose field's constructor recurs: the application, with its arguments as code makes them.
    pub(crate) fn next_step(&mut self, env: Env, x: u32, args: &'h [Tm]) -> Option<Val> {
        let (cases, sort) = self.get(env, x).as_unmade()?;
        let on = self.force(self.get(env, x + 1));
        if !self.recurs_at(on) {
            return None;
        }
        let (t, lv) = (Tm(self.aux(cases)), Lenv::of(self.part(cases, 0)));
        let strict = match self
            .ends(on)
            .then(|| self.strict_in_cases(t, lv, args.len()).0)
        {
            Some(APPLIES) => self.forced_by_held(cases, args.len()),
            found => found.unwrap_or(0),
        };
        let from = self.sp;
        for (k, &arg) in (0..).zip(args) {
            let v = match strict.unbounded_shr(k) & 1 {
                1 => self.head(env, arg),
                _ => self.tried(env, arg),
            };
            self.push(v);
        }
        let hypothesis = self.mk_frame(Kind::Elim, sort, on, [cases]);
        Some(self.mk_frame(Kind::App, 0, hypothesis, self.pushed(from).iter()))
    }

    fn tried(&mut self, env: Env, t: Tm) -> Val {
        self.meter.probe();
        let head = |m: &Self| Some((m.terms.var(m.terms.app(t)?.0)?, m.terms.app(t)?.1));
        let Some((x, args, (cases, sort))) =
            head(self).and_then(|(x, args)| Some((x, args, self.get(env, x).as_unmade()?)))
        else {
            return self.later(env, t);
        };
        let mark = self.sp;
        self.frame(Lenv::NONE, [cases, self.get(env, x + 1)]);
        for &arg in args {
            let v = self.tried(env, arg);
            self.push(v);
        }
        let v = self.try_unroll(sort, mark, true);
        self.sp = mark;
        v
    }

    /// Arguments of a recursion. One that applies a hypothesis would, as a thunk, be a new key at each call.
    fn push_unrolled(&mut self, env: Env, ts: &'h [Tm]) {
        for &t in ts {
            let v = self.unrolled(env, t).unwrap_or_else(|| self.later(env, t));
            self.push(v);
        }
    }

    /// If `t` applies a hypothesis, and a trial is due and ends: its value, with calls folded.
    pub(crate) fn unrolled(&mut self, env: Env, t: Tm) -> Option<Val> {
        self.meter.probe();
        let (f, args) = self.terms.app(t)?;
        let x = self.terms.var(f)?;
        let (cases, sort) = self.get(env, x).as_unmade()?;
        if self.unrolling == UNROLLED {
            return None;
        }
        self.meter.probe();
        let mark = self.sp;
        self.frame(Lenv::NONE, [cases, self.get(env, x + 1)]);
        self.unrolling += 1;
        self.push_unrolled(env, args);
        self.unrolling -= 1;
        Some(self.unroll(sort, mark))
    }

    /// The same of cases, field and arguments, which have been pushed from `mark` on, or else their application.
    pub(crate) fn try_unroll(&mut self, sort: u32, mark: usize, due: bool) -> Val {
        // trials take no more than four times the other work, and one that fails doubles the next
        let (began, (spent, failed)) = (self.meter.spent(), self.unrolled);
        let (work, all) = (TRIAL << failed.min(40), self.pushed(mark));
        for (at, v) in (mark..).zip(all.iter()) {
            let known = self.at_hand(v);
            self.slot(at).set(known.unwrap_or(v).0);
        }
        let mut value = None;
        if due && spent + work <= 4 * (began - spent + TRIAL) {
            let outer = std::mem::take(&mut self.unrolling);
            value = self.trial(work, |m| m.unroll(sort, mark));
            self.unrolling = outer;
            self.unrolled = (
                spent + self.meter.spent() - began,
                failed + u32::from(value.is_none()),
            );
        }
        value.unwrap_or_else(|| {
            let hypothesis = self.mk_frame(Kind::Elim, sort, all.get(1), [all.get(0)]);
            self.mk_frame(Kind::App, 0, hypothesis, all.from(2).iter())
        })
    }

    fn unroll(&mut self, sort: u32, mark: usize) -> Val {
        self.meter.probe();
        self.unrolling += 1;
        let (cases, rest) = (self.pushed(mark).get(0), self.pushed(mark + 2));
        let on = self.force(self.pushed(mark).get(1));
        self.slot(mark + 1).set(on.0);
        let key = self.mk(Kind::Unrolled, 0, self.pushed(mark).iter());
        if self.cell(key) == Val::NONE {
            let rest = Args::Values(rest);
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
            _ => self.head(inner, texts[indices]),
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
        let owner = match shared {
            Shared::Text(..) => self.owner(text),
            Shared::Values(_) => DataId(self.aux(cases)),
        };
        assert!(row.data == owner, "a constructor of the declaration");
        let takes = row.takes as usize;
        self.meter.words(fields.len());
        self.meter.many(takes - fields.len());
        let info = || &self.g.data(row.data).info().cons[row.at as usize];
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
                let next = self.apply(f, all, mode);
                let f = self.finish(next, mode);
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
                    |recs| recs >> k.min(31) & 1 == 1 && k < 32,
                ) {
                    left -= 1;
                    let mut hypothesis = Val::NONE;
                    if mask >> left.min(63) & 1 == 1 {
                        if cases == Val::NONE {
                            cases = self.close(Kind::Cases, env, text);
                        }
                        hypothesis = match info {
                            Ok(_) if row.sort < 4 && !cfg!(antt_plain_way) => {
                                Val::unmade(cases, row.sort)
                            }
                            _ => self.hypothesis(
                                cases,
                                row.data,
                                &self.g.data(row.data).info().cons[row.at as usize],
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
    pub(crate) fn hypothesis(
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
        let (data, mark) = (self.data_decl(d), self.sp);
        let part = self.elim_part(cases, None);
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
