// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluation. A call stays folded until its head form is asked for.

use crate::globals::{ConId, DataId, DefId, RecId};
use crate::machine::Machine;
use crate::native::{LOG2, arity};
use crate::reads::Read;
use crate::shape::{DefRow, is_closure, referent};
use crate::term::{Labels, Level, Levels, MAX_ARGS, Name, Node, Tm};
use crate::value::*;

/// Arguments: texts still to evaluate, or values.
#[derive(Clone, Copy)]
pub(crate) enum Args<'h> {
    Terms(Env, &'h [Tm]),
    Values(Run<'h>),
}

impl<'h> Args<'h> {
    pub(crate) const NONE: Args<'static> = Args::Values(Run::EMPTY);

    #[inline(always)]
    pub(crate) fn len(self) -> usize {
        match self {
            Args::Terms(_, ts) => ts.len(),
            Args::Values(vs) => vs.len(),
        }
    }

    #[inline(always)]
    pub(crate) fn split(self, k: usize) -> (Args<'h>, Args<'h>) {
        match self {
            Args::Terms(env, ts) => (Args::Terms(env, &ts[..k]), Args::Terms(env, &ts[k..])),
            Args::Values(vs) => (Args::Values(vs.to(k)), Args::Values(vs.from(k))),
        }
    }
}

/// How far a term is evaluated.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
pub(crate) enum Mode {
    /// nothing is unfolded or forced
    Folded,
    /// the same, but a hypothesis at arguments is carried out
    Unrolled,
    /// the head form is wanted, so what stands in its way is forced; a call in the last place is handed back folded
    Eager,
}

/// What an elimination comes to: a value, or a term to go on with. Two words, to be handed back in registers.
#[derive(Clone, Copy)]
pub(crate) struct Next {
    /// the environment's top over the term; 0 for a value
    place: u64,
    /// the value, or the environment's levels and symbols
    word: Val,
}

#[inline(always)]
pub(crate) fn done(v: Val) -> Next {
    Next { place: 0, word: v }
}

#[inline(always)]
pub(crate) fn go(env: Env, t: Tm) -> Next {
    Next {
        place: (env.top as u64) << 32 | u64::from(t.0),
        word: env.lv.word(),
    }
}

impl Next {
    #[inline(always)]
    fn get(self) -> Result<Val, (Env, Tm)> {
        let env = Env {
            top: (self.place >> 32) as usize,
            lv: Lenv::of(self.word),
        };
        if self.place == 0 {
            Ok(self.word)
        } else {
            Err((env, Tm(self.place as u32)))
        }
    }
}

impl<'h> Machine<'h> {
    /// The value of a term, with calls folded.
    #[inline]
    pub fn eval(&mut self, env: Env, t: Tm) -> Val {
        if self.terms.closed(t) && !cfg!(antt_plain_way) {
            return self.eval_closed(env.lv, t);
        }
        let mark = self.sp;
        let v = self.run(env, t, Mode::Folded);
        self.sp = mark;
        v
    }

    /// The same of what is to be eliminated: a closure at arguments is run once.
    pub(crate) fn principal(&mut self, env: Env, t: Tm) -> Val {
        let closure = |m: &mut Self, f| {
            let f = m.fetch(env, m.terms.var(f)?);
            (f.tag() == Tag::Lam && m.kind(f) == Kind::Clo && !cfg!(antt_plain_way)).then_some(f)
        };
        let Some((f, args)) = self
            .terms
            .app(t)
            .and_then(|(f, args)| Some((closure(self, f)?, args)))
        else {
            return self.eval(env, t);
        };
        let mark = self.sp;
        self.push(f);
        self.push_args(Args::Terms(env, args));
        let key = self.mk(Kind::Unrolled, 0, self.pushed(mark).iter());
        if self.cell(key) == Val::NONE {
            let next = self.apply(f, Args::Values(self.pushed(mark + 1)), Mode::Folded);
            let v = self.finish(next, Mode::Folded);
            self.set_cell(key, v);
        }
        self.sp = mark;
        self.cell(key)
    }

    /// The same of a closed term, which is kept for the task.
    fn eval_closed(&mut self, lv: Lenv, t: Tm) -> Val {
        let lv = Self::trim(lv, self.terms.flags(t));
        let key = [lv.word().0, t.0.into()];
        match Val(self.closed_values.get(key)) {
            Val::NONE => {
                let mark = self.sp;
                let v = self.run(Env { top: mark, lv }, t, Mode::Folded);
                self.sp = mark;
                kept(SYM, v);
                #[cfg(antt_lower_at_once)]
                self.audit(Val::NONE, lv.held(), v);
                self.closed_values.put(key, v.0);
                v
            }
            known => known,
        }
    }

    /// A closed term under level arguments and symbols.
    pub fn closed(&mut self, lv: Lenv, t: Tm) -> Val {
        self.eval(Env { top: self.sp, lv }, t)
    }

    #[inline(always)]
    pub(crate) fn finish(&mut self, next: Next, mode: Mode) -> Val {
        next.get().unwrap_or_else(|(env, t)| self.run(env, t, mode))
    }

    #[inline(always)]
    pub(crate) fn push_args(&mut self, args: Args<'h>) {
        match args {
            Args::Terms(env, ts) => {
                self.terms.ahead(ts);
                for &t in ts {
                    let v = self.later(env, t);
                    self.push(v);
                }
            }
            Args::Values(vs) => _ = self.frame(Lenv::NONE, vs.iter()),
        }
    }

    /// The arguments as values, on the stack if they were texts.
    #[inline(always)]
    pub(crate) fn values(&mut self, args: Args<'h>) -> Run<'h> {
        if let Args::Values(vs) = args {
            return vs;
        }
        let from = self.sp;
        self.push_args(args);
        self.pushed(from)
    }

    /// What the reference `t`, written with the levels `ls`, is read under.
    #[inline(always)]
    pub(crate) fn lenv_of(&mut self, lv: Lenv, t: Tm, ls: Levels) -> Lenv {
        let lv = Self::trim(lv, self.terms.flags(t));
        let open = lv.levels() != Levels::NONE;
        let levels = if open {
            self.inst_levels(ls, lv.levels())
        } else {
            ls
        };
        Lenv::new(levels, lv.held())
    }

    /// The result may wait. The stack is left as it is.
    pub(crate) fn run(&mut self, mut env: Env, mut t: Tm, mode: Mode) -> Val {
        self.meter.probe();
        loop {
            self.tick();
            let next = match self.terms.node(t) {
                Node::Var(x) => return self.fetch(env, x),
                Node::App(f, args) => match self.terms.node(f) {
                    Node::Def(d, ls) => {
                        let (lv, from) = (self.lenv_of(env.lv, f, ls), self.sp);
                        match *args {
                            // an operation's arguments are forced from the left as long as they are numerals
                            [x, y]
                                if mode == Mode::Eager
                                    && (1..LOG2).contains(&self.def_row(d).op) =>
                            {
                                let x = self.head(env, x);
                                self.push(x);
                                let y = match Self::is_literal(x) {
                                    true => self.head(env, y),
                                    false => self.later(env, y),
                                };
                                self.push(y);
                            }
                            _ => self.push_args(Args::Terms(env, args)),
                        }
                        return self.call(d, lv, self.pushed(from));
                    }
                    Node::Var(x) => {
                        if mode == Mode::Unrolled
                            && let Some(v) = self.unrolled(env, t)
                        {
                            return v;
                        }
                        if mode == Mode::Eager
                            && let Some(v) = self.next_step(env, x, args)
                        {
                            return v;
                        }
                        let f = self.fetch(env, x);
                        self.apply(f, Args::Terms(env, args), mode)
                    }
                    Node::Elim(.., shared, _) if args.len() == shared as usize => {
                        return self.close(Kind::Cases, env, t);
                    }
                    Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..) => {
                        self.declared(env, f, args, mode)
                    }
                    Node::App(..) if let Some((_, indices, _)) = self.terms.cases(f) => {
                        // (at a call that waits its folded value runs nothing, and is shared with all who meet this text)
                        let head = |on| self.terms.app(on).map_or(on, |it| it.0);
                        if let (Mode::Eager, true, Some(&on)) =
                            (mode, self.terms.closed(t), args.get(indices))
                            && self.terms.def(head(on)).is_some()
                            && self.eval(env, on).waits()
                        {
                            return self.eval(env, t);
                        }
                        self.elim_text(env, f, Args::Terms(env, args), mode)
                    }
                    _ => {
                        let f = match mode {
                            Mode::Eager if self.terms.app(f).is_none() => self.head(env, f),
                            _ => self.eval(env, f),
                        };
                        self.apply(f, Args::Terms(env, args), mode)
                    }
                },
                Node::Def(d, ls) => {
                    let lv = self.lenv_of(env.lv, t, ls);
                    return self.call(d, lv, Run::EMPTY);
                }
                Node::Let(_, x, body) => {
                    let x = match self.terms.mask(body) & 1 == 0 && !cfg!(antt_plain_way) {
                        true => Val::NONE,
                        false => self.later(env, x),
                    };
                    env = self.on_top(env, t);
                    go(self.bind(env, x), body)
                }
                Node::The(_, x) => go(env, x),
                Node::Lam(..) => return self.close(Kind::Clo, env, t),
                Node::Con(c, fields) => {
                    let fields = self.values(Args::Terms(env, fields));
                    return self.con(c, fields);
                }
                Node::Rec(labels, fields) => {
                    let fields = self.values(Args::Terms(env, fields));
                    return self.mk(Kind::Rec, labels.0, fields.iter());
                }
                Node::Proj(r, label) => {
                    let r = match mode {
                        Mode::Folded | Mode::Unrolled => self.principal(env, r),
                        _ => self.head(env, r),
                    };
                    return self.proj(r, label);
                }
                Node::Nat(n) => return Val::nat(n),
                Node::Char(c) => return Val::imm(Imm::Char, c.into()),
                Node::Big(_) | Node::Str(_) => return self.literal_text(t),
                Node::Type(l) => return self.universe(l, env.lv.levels()),
                Node::Pi(..) => return self.close(Kind::Pi, env, t),
                Node::RecTy(..) => return self.close(Kind::RecTy, env, t),
                Node::Ext(..) => return self.close(Kind::Ext, env, t),
                Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..) => {
                    self.declared(env, t, &[], mode)
                }
                Node::Moved(inner, at) => {
                    self.push_args(Args::Terms(env, at));
                    go(
                        Env {
                            top: self.sp,
                            ..env
                        },
                        inner,
                    )
                }
                Node::Delay(x) => return self.delay(env, x),
                Node::Later(x) => return self.close(Kind::Thunk, env, x),
                _ => return self.eval_cube(env, t),
            };
            match next.get() {
                Ok(v) => return v,
                Err(more) => (env, t) = more,
            }
        }
    }

    pub fn universe(&mut self, l: Level, args: Levels) -> Val {
        let l = if args == Levels::NONE {
            l
        } else {
            self.inst_level(l, args)
        };
        Val::imm(Imm::Type, l.0)
    }

    /// The type of a reference.
    pub fn def_type(&mut self, d: DefId, lv: Lenv) -> Val {
        self.reads.note(Read::Text, d.0);
        let ty = self.g.def(d).reference_type(self.terms);
        let thunk = self.later(Env { top: self.sp, lv }, ty);
        self.open(thunk)
    }

    /// A reference at arguments, folded.
    pub fn call(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
        if !args.is_empty() || cfg!(antt_plain_way) {
            return self.call_anew(d, lv, args);
        }
        let key = [lv.word().0, 1 << 32 | u64::from(d.0)];
        match Val(self.closed_values.get(key)) {
            Val::NONE => {
                let v = self.call_anew(d, lv, args);
                kept(SYM, v);
                self.closed_values.put(key, v.0);
                v
            }
            known => known,
        }
    }

    fn call_anew(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
        self.meter.probe();
        let row = self.def_row(d);
        if row.alias()
            && row.sealed()
            && let Some((d, lv, star)) = self.see_through(row, lv)
        {
            let from = self.sp;
            self.frame(lv, star.into_iter().chain(args.iter()));
            let v = self.call(d, lv, self.pushed(from));
            self.sp = from;
            return v;
        }
        let kind = if row.op != 0 && args.len() >= arity(row.op) {
            if let Some(answer) = self.answer_at_sight(row.op, d, args) {
                return answer;
            }
            Kind::Op
        } else if row.op != 0
            || !self.unfolds(row, lv.held())
                && (row.sealed() || !self.waits(row) && self.reads.has(Read::Body, d.0))
        {
            // (an operation short of arguments is a function, which η makes whole)
            Kind::Rigid
        } else {
            if let Some(answer) = self.method_at_sight(d, row, lv, args) {
                return answer;
            }
            Kind::Call
        };
        if args.len() >> 14 == 0 {
            let (header, like) = (
                Header::new(kind, args.len() + 1, d.0),
                kind.tag() as u64 | row.sym(),
            );
            let made = self.make_after(header, like, lv.word(), (args.len() as u16, args.iter()));
            return made.expect("made");
        }
        let parts = [lv.word()].into_iter().chain(args.iter());
        self.make(kind, kind.tag(), d.0, row.sym(), parts)
    }

    /// The answer of a call that is known to give an operation, as a method of an instance does.
    fn method_at_sight(&mut self, d: DefId, row: DefRow, lv: Lenv, args: Run<'h>) -> Option<Val> {
        let takes = usize::from(row.takes);
        if args.len() <= takes || !self.reads.has(Read::Body, d.0) {
            return None;
        }
        let (f, rest) = (self.call(d, lv, args.to(takes)), args.from(takes));
        let known = self.cell(f);
        let whole = known.tag() == Tag::Ne && self.kind(known) == Kind::Rigid;
        let other = (whole && self.parts(known).len() == 1).then(|| DefId(self.aux(known)))?;
        let op = self.def_row(other).op;
        (op != 0 && rest.len() == arity(op))
            .then(|| self.answer_at_sight(op, other, rest))
            .flatten()
    }

    /// The reference that the body of an alias is, where it has a body.
    fn see_through(&mut self, row: DefRow, lv: Lenv) -> Option<(DefId, Lenv, Option<Val>)> {
        self.meter.probe();
        if !self.unfolds(row, lv.held()) {
            return None;
        }
        self.tick();
        let body = self.open_body(row, lv.held());
        let (reference, star) = referent(self.terms, body)?;
        let (other, ls) = self.terms.def(reference)?;
        Some((
            other,
            self.lenv_of(lv, reference, ls),
            star.then_some(Val::STAR),
        ))
    }

    /// A folded call's body at its arguments.
    pub(crate) fn unfold(&mut self, call: Val, mode: Mode) -> Next {
        let (d, parts) = (DefId(self.aux(call)), self.parts(call));
        let lv = Lenv::of(parts.get(0));
        let row = self.def_row(d);
        if self.found_wanting(row) {
            return done(self.call_anew(d, lv, parts.from(1)));
        }
        let body = self.open_body(row, lv.held());
        let (now, rest) =
            Args::Values(parts.from(1)).split((parts.len() - 1).min(row.takes.into()));
        // what the body makes of the arguments that it binds is shared
        if rest.len() > 0 && row.op == 0 {
            let now = self.values(now);
            let f = self.call(d, lv, now);
            let f = match mode {
                Mode::Folded if f.waits() => self.step(f),
                _ => self.force(f),
            };
            return self.apply(f, rest, mode);
        }
        self.beta(
            Env { top: self.sp, lv },
            body,
            Args::Values(parts.from(1)),
            mode,
        )
    }

    /// The text `f`, in an environment on top of the stack, at arguments.
    #[inline(never)]
    pub(crate) fn beta(&mut self, mut env: Env, mut f: Tm, mut args: Args<'h>, mode: Mode) -> Next {
        loop {
            let (lams, inner) = self.terms.lams(f);
            let (now, rest) = args.split(args.len().min(lams as usize));
            self.push_args(now);
            env.top = self.sp;
            if now.len() < lams as usize {
                for _ in 0..now.len() {
                    let Node::Lam(_, body) = self.terms.node(f) else {
                        unreachable!()
                    };
                    f = body;
                }
                return done(self.close(Kind::Clo, env, f));
            }
            if rest.len() == 0 {
                return go(env, inner);
            }
            match self.terms.node(inner) {
                Node::Let(_, x, body) if is_closure(self.terms, x) => {
                    let x = self.later(env, x);
                    self.push(x);
                    (f, args) = (body, rest);
                }
                _ => {
                    let f = self.run(env, inner, mode);
                    return self.apply(f, rest, mode);
                }
            }
        }
    }

    pub fn app(&mut self, f: Val, a: Val) -> Val {
        self.apps(f, [a])
    }

    pub fn apps(&mut self, f: Val, args: impl IntoIterator<Item = Val>) -> Val {
        let mark = self.sp;
        self.frame(Lenv::NONE, args);
        let next = self.apply(f, Args::Values(self.pushed(mark)), Mode::Folded);
        let v = self.finish(next, Mode::Folded);
        self.sp = mark;
        v
    }

    pub(crate) fn apply(&mut self, f: Val, args: Args<'h>, mode: Mode) -> Next {
        self.meter.probe();
        if args.len() == 0 {
            return done(f);
        }
        // (as an object the call is made once, and code can run it)
        if mode == Mode::Eager && f.tag() == Tag::Lam && self.warm(1) {
            let takes = match (self.kind(f), Tm(self.aux(f))) {
                (Kind::Clo, t) => args.len().min(self.terms.lams(t).0 as usize),
                (Kind::Cases, t) => 1 + self.terms.cases(t).expect("cases").1,
                _ => usize::MAX,
            };
            if takes <= args.len() {
                let (now, rest) = args.split(takes);
                let now = self.values(now);
                let call = self.mk(Kind::Put, 0, [f].into_iter().chain(now.iter()));
                return self.apply(call, rest, mode);
            }
        }
        self.apply_now(f, args, mode)
    }

    /// The same, but that a closure is entered in any case.
    pub(crate) fn apply_now(&mut self, f: Val, args: Args<'h>, mode: Mode) -> Next {
        self.meter.probe();
        let (header, parts) = (self.header(f), self.parts(f));
        let (first, rest) = args.split(1);
        let g = match header.kind() {
            Kind::Clo => {
                let (env, t) = self.enter(f);
                return self.beta(env, t, args, mode);
            }
            Kind::Line => {
                let (env, t) = self.enter(f);
                self.push_args(first);
                let env = Env {
                    top: self.sp,
                    ..env
                };
                if rest.len() == 0 {
                    return go(env, t);
                }
                self.run(env, t, mode)
            }
            Kind::Delay => self.uncover(parts.get(0)),
            Kind::DimClo | Kind::Native => {
                let a = self.values(first).get(0);
                self.inst_cube(f, a)
            }
            Kind::Cases => {
                let (sort, indices, _) = self.terms.cases(Tm(header.aux())).expect("cases");
                if args.len() <= indices {
                    let part = self.elim_part(f, None);
                    return self.apply(part, args, mode);
                }
                let (now, rest) = args.split(indices + 1);
                let now = self.values(now);
                let on = now.get(indices);
                let on = if mode < Mode::Eager {
                    on
                } else {
                    self.force(on)
                };
                return self.elim_on(sort, f, now.to(indices), on, rest, mode);
            }
            kind @ (Kind::ElimPart | Kind::DataPart) => {
                let front = [parts.get(0), parts.get(1)];
                return self.saturate(kind, header.aux(), &front, parts.from(2), args, mode);
            }
            kind @ (Kind::RecordPart | Kind::PathConPart) => {
                return self.saturate(
                    kind,
                    header.aux(),
                    &[parts.get(0)],
                    parts.from(1),
                    args,
                    mode,
                );
            }
            Kind::Thunk | Kind::Put if mode == Mode::Folded && self.is_put_off(f) => {
                let args = self.values(args);
                return done(self.mk(Kind::Put, 0, [f].into_iter().chain(args.iter())));
            }
            Kind::Thunk | Kind::Moved | Kind::Put => {
                let f = match mode == Mode::Eager {
                    true => self.force(f),
                    false => self.open(f),
                };
                return self.apply(f, args, mode);
            }
            // (so many are not to be copied at each step of a recursion that takes them one by one)
            kind if mode == Mode::Eager
                && f.waits()
                && args.len() > MAX_ARGS
                && kind != Kind::Call =>
            {
                let f = self.force(f);
                return self.apply(f, args, mode);
            }
            Kind::Rigid | Kind::Call => {
                let from = self.sp;
                self.push_args(Args::Values(parts.from(1)));
                self.push_args(args);
                return done(self.call(
                    DefId(header.aux()),
                    Lenv::of(parts.get(0)),
                    self.pushed(from),
                ));
            }
            Kind::App => {
                let args = self.values(args);
                let all = parts.from(1).iter().chain(args.iter());
                return done(self.mk_frame(Kind::App, 0, parts.get(0), all));
            }
            _ => {
                assert!(f.neutral(), "a function");
                let args = self.values(args);
                return done(self.mk_frame(Kind::App, 0, f, args.iter()));
            }
        };
        self.apply(g, rest, mode)
    }

    /// A declared constant as it is written.
    fn declared(&mut self, env: Env, t: Tm, args: &'h [Tm], mode: Mode) -> Next {
        let (kind, id, ls, sort) = match self.terms.node(t) {
            Node::Data(d, sort, ls) => (Kind::DataPart, d.0, ls, Some(sort)),
            Node::Elim(d, sort, ls, ..) => (Kind::ElimPart, d.0, ls, Some(sort)),
            Node::Record(r, ls) => (Kind::RecordPart, r.0, ls, None),
            Node::PathCon(c, ls) => (Kind::PathConPart, c.0, ls, None),
            _ => unreachable!(),
        };
        let front = [
            self.lenv_of(env.lv, t, ls).word(),
            Val::nat(sort.unwrap_or(0).into()),
        ];
        let front = &front[..1 + usize::from(sort.is_some())];
        self.saturate(kind, id, front, Run::EMPTY, Args::Terms(env, args), mode)
    }

    /// Of a constant that is short of arguments: how many it takes, what it is then, and its declaration.
    pub(crate) fn arity_of(&mut self, kind: Kind, id: u32, sort: Val) -> (usize, Kind, u32) {
        let sort = || sort.as_nat().expect("a sort") as usize;
        match kind {
            Kind::RecordPart => (self.record_decl(RecId(id)).params.len(), Kind::Record, id),
            Kind::PathConPart => {
                let con = self.g.con(ConId(id));
                let data = self.data_decl(con.data);
                let dims = data.cons[con.at as usize].dims;
                (
                    data.params.len() + (con.fields + dims) as usize,
                    Kind::PathCon,
                    con.data.0,
                )
            }
            _ => {
                let data = self.data_decl(DataId(id));
                let former = data.params.len() + data.sorts[sort()].indices.len();
                match kind {
                    Kind::DataPart => (former, Kind::Data, id),
                    _ => (
                        former + data.sorts.len() + data.cons.len() + 1,
                        Kind::Elim,
                        id,
                    ),
                }
            }
        }
    }

    /// A declared constant that has the arguments `before` is given more.
    fn saturate(
        &mut self,
        kind: Kind,
        id: u32,
        front: &[Val],
        before: Run<'h>,
        args: Args<'h>,
        mode: Mode,
    ) -> Next {
        let sort = || front[1].as_nat().expect("a sort") as usize;
        let (arity, whole, owner) = self.arity_of(kind, id, front[front.len() - 1]);
        let (now, rest) = args.split(args.len().min(arity - before.len()));
        let from = self.sp;
        self.push_args(Args::Values(before));
        self.push_args(now);
        let all = self.pushed(from);
        let sym = if self.g.sym(owner) != 0 { SYM } else { 0 };
        if let (Kind::Record, true, ..0x4000) = (whole, args.len() == now.len(), arity)
            && all.len() == arity
        {
            let (header, like) = (Header::new(whole, arity + 1, id), Tag::Obj as u64 | sym);
            let made = self.make_after(header, like, front[0], (arity as u16, all.iter()));
            return done(made.expect("made"));
        }
        let parts = |run: Run<'h>| front.iter().copied().chain(run.iter());
        if all.len() < arity {
            return done(self.make(kind, Tag::Lam, id, sym, parts(all)));
        }
        match whole {
            Kind::Elim => {
                let shared = arity - 1 - self.data_decl(DataId(id)).sorts[sort()].indices.len();
                let cases = self.make(kind, Tag::Lam, id, sym, parts(all.to(shared)));
                let (indices, on) = (all.to(arity - 1).from(shared), all.get(arity - 1));
                let on = if mode < Mode::Eager {
                    on
                } else {
                    self.force(on)
                };
                self.elim_on(sort() as u32, cases, indices, on, rest, mode)
            }
            Kind::PathCon => {
                let v = self.path_con(ConId(id), Lenv::of(front[0]), all);
                self.apply(v, rest, mode)
            }
            _ => {
                assert!(rest.len() == 0, "a type is no function");
                done(self.make(whole, whole.tag(), id, sym, parts(all)))
            }
        }
    }

    pub fn proj(&mut self, r: Val, label: Name) -> Val {
        let r = if r.tag() == Tag::Cell && self.is_put_off(r) {
            r
        } else {
            self.open(r)
        };
        match r.tag() {
            Tag::Rec => {
                let labels = self.terms.labels(Labels(self.aux(r)));
                let k = labels.iter().position(|&l| l == label).expect("a field");
                self.meter.tick(k as u64 / 64);
                self.part(r, k)
            }
            Tag::Cell if self.is_put_off(r) => self.mk(Kind::Put, label.0 + 1, [r]),
            _ => {
                assert!(r.neutral(), "a record");
                self.mk_frame(Kind::Proj, label.0, r, [])
            }
        }
    }

    /// The domain of a Π type in head form.
    pub fn pi_dom(&mut self, pi: Val) -> Val {
        assert!(pi.tag() == Tag::Pi);
        if self.cell(pi) == Val::NONE {
            let mark = self.sp;
            let (env, t) = self.enter(pi);
            let Node::Pi(a, _) = self.terms.node(t) else {
                unreachable!()
            };
            let a = self.eval(env, a);
            self.sp = mark;
            self.set_cell(pi, a);
        }
        self.cell(pi)
    }

    /// Its codomain at an argument.
    pub fn pi_cod(&mut self, pi: Val, arg: Val) -> Val {
        assert!(pi.tag() == Tag::Pi);
        let mark = self.sp;
        let (env, t) = self.enter(pi);
        let Node::Pi(_, b) = self.terms.node(t) else {
            unreachable!()
        };
        let env = self.bind(env, arg);
        let b = self.run(env, b, Mode::Folded);
        self.sp = mark;
        b
    }
}
