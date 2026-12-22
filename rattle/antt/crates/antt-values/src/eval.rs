// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluation. A call stays folded until its head form is asked for.

use crate::globals::{ConId, DataId, DefId, RecId};
use crate::machine::Machine;
use crate::native::arity;
use crate::shape::{DefRow, is_closure, referent};
use crate::term::{Labels, Level, Levels, Name, Node, Tm};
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
    /// the same, but calls are entered at once, and the arguments that they force are forced first
    Direct,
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
        if self.terms.loose(t) == 0 {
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
            (f.tag() == Tag::Lam && m.kind(f) == Kind::Clo).then_some(f)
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
                for &t in ts {
                    let v = self.later(env, t);
                    self.push(v);
                }
            }
            Args::Values(vs) => {
                for v in vs.0 {
                    self.push(Val(v.get()));
                }
            }
        }
    }

    /// In a direct run: the texts that `strict` names are forced.
    #[inline(always)]
    pub(crate) fn push_strictly(&mut self, args: Args<'h>, mut strict: u32) {
        let Args::Terms(env, ts) = args else {
            return self.push_args(args);
        };
        for &t in ts {
            let v = if strict & 1 == 1 {
                self.strictly(env, t)
            } else {
                self.later(env, t)
            };
            self.push(v);
            strict >>= 1;
        }
    }

    /// The head form; if that is stuck, the folded value, which knows it.
    #[inline(always)]
    pub(crate) fn strictly(&mut self, env: Env, t: Tm) -> Val {
        match self.head(env, t, Mode::Direct) {
            v if v.tag() == Tag::Ne => self.folded_for(env, t, v),
            v => v,
        }
    }

    #[cold]
    fn folded_for(&mut self, env: Env, t: Tm, head: Val) -> Val {
        let folded = self.later(env, t);
        let folded = self.open(folded);
        if folded.waits() && self.cell(folded) == Val::NONE {
            self.set_cell(folded, head);
        }
        folded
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
    pub fn lenv_of(&mut self, lv: Lenv, t: Tm, ls: Levels) -> Lenv {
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
        let entry = self.sp;
        loop {
            self.tick();
            let next = match self.terms.node(t) {
                Node::Var(x) if mode == Mode::Direct && self.get(env, x).as_unmade().is_some() => {
                    self.recur(env, x, Args::NONE)
                }
                Node::Var(x) => return self.fetch(env, x),
                Node::App(f, args) => match self.terms.node(f) {
                    Node::Def(d, ls) => {
                        let lv = self.lenv_of(env.lv, f, ls);
                        if mode != Mode::Direct {
                            let args = self.values(Args::Terms(env, args));
                            return self.call(d, lv, args);
                        }
                        self.direct_call(d, lv, Run::EMPTY, Args::Terms(env, args))
                    }
                    Node::Var(x)
                        if mode == Mode::Direct && self.get(env, x).as_unmade().is_some() =>
                    {
                        self.recur(env, x, Args::Terms(env, args))
                    }
                    Node::Var(x) => {
                        if mode == Mode::Unrolled
                            && let Some(v) = self.unrolled(env, t)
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
                    Node::App(..) if self.terms.cases(f).is_some() => {
                        self.elim_text(env, f, Args::Terms(env, args), mode)
                    }
                    _ => {
                        let f = match mode {
                            Mode::Direct => self.head(env, f, mode),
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
                    let x = match mode {
                        _ if self.terms.mask(body) & 1 == 0 => Val::NONE,
                        Mode::Direct if self.forced(body, env.lv.held()) & 1 == 1 => {
                            self.strictly(env, x)
                        }
                        _ => self.later(env, x),
                    };
                    if self.terms.rooted(t) {
                        go(self.let_rooted(env, t, body, x, entry), body)
                    } else {
                        env = self.on_top(env, t);
                        go(self.bind(env, x), body)
                    }
                }
                Node::The(_, x) | Node::Both(x, _) => go(env, x),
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
                        _ => self.head(env, r, mode),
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
                Node::Blank(id) => return self.blank_in(env, id, t),
                Node::Moved(inner, at) => {
                    if self.terms.rooted(inner) {
                        self.push(Val::NONE);
                    }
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
        self.universe_at(l)
    }

    /// The type of a reference.
    pub fn def_type(&mut self, d: DefId, lv: Lenv) -> Val {
        let ty = self.type_text(d);
        let thunk = self.later(Env { top: self.sp, lv }, ty);
        self.open(thunk)
    }

    /// A reference at arguments, folded.
    pub fn call(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
        if !args.is_empty() {
            return self.call_anew(d, lv, args);
        }
        let key = [lv.word().0, 1 << 32 | u64::from(d.0)];
        match Val(self.closed_values.get(key)) {
            Val::NONE => {
                let v = self.call_anew(d, lv, args);
                self.closed_values.put(key, v.0);
                v
            }
            known => known,
        }
    }

    /// It holds all its arguments: its body has not been read.
    fn call_anew(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
        self.meter.probe();
        let row = self.def_row(d);
        let kind = if row.op != 0 && args.len() >= arity(row.op) {
            Kind::Op
        } else if row.op == 0 && self.unfolds_here(row, lv.held()) {
            Kind::Call
        } else {
            Kind::Rigid
        };
        let own = row.sym() | self.lv_bit(lv);
        self.make_of((kind, kind.tag(), d.0), own, [lv.word()], args)
    }

    /// The reference that the body of an alias is, where it has a body.
    fn see_through(&mut self, row: DefRow, lv: Lenv) -> Option<(DefId, Lenv, Option<Val>)> {
        let body = self.enter_body(row, lv.held())?;
        let (reference, star) = referent(self.terms, body)?;
        let (other, ls) = self.terms.def(reference)?;
        self.meter.probe();
        self.tick();
        Some((
            other,
            self.lenv_of(lv, reference, ls),
            star.then_some(Val::STAR),
        ))
    }

    /// A call in the last place of a direct run, at the values `before` and further arguments.
    #[inline(never)]
    pub(crate) fn direct_call(
        &mut self,
        mut d: DefId,
        mut lv: Lenv,
        mut before: Run<'h>,
        mut args: Args<'h>,
    ) -> Next {
        self.meter.probe();
        // (operations nest through here, so that the frame stays small)
        loop {
            let row = &self.behind_aliases(&mut d, &mut lv);
            let (all, takes) = (before.len() + args.len(), usize::from(row.takes));
            if row.op != 0 && all == arity(row.op) {
                return done(self.direct_op(d, row, lv, before, &args));
            }
            let body = if row.op == 0 && all >= takes {
                self.enter_body(*row, lv.held())
            } else {
                None
            };
            if body.is_none() || all == takes {
                return self.whole_call((d, lv), row, body, before, &args);
            }
            let f = self.function_of((d, lv), takes, before, &mut args);
            if !matches!(self.kind(f), Kind::Call | Kind::Rigid) || !self.takes_more(f) {
                return self.apply(f, args, Mode::Direct);
            }
            let parts = self.parts(f);
            (d, lv, before) = (DefId(self.aux(f)), Lenv::of(parts.get(0)), parts.from(1));
        }
    }

    #[inline(never)]
    fn behind_aliases(&mut self, d: &mut DefId, lv: &mut Lenv) -> DefRow {
        let shaped = |m: &mut Self, d, lv: Lenv| match m.def_row(d) {
            row if row.op != 0 => row,
            _ => m.shaped(d, lv.held()),
        };
        let mut row = shaped(self, *d, *lv);
        while row.alias()
            && let Some((other, under, None)) = self.see_through(row, *lv)
        {
            (*d, *lv, row) = (other, under, shaped(self, other, under));
        }
        row
    }

    fn takes_more(&mut self, call: Val) -> bool {
        call.stuck() || self.cell(call) == Val::NONE && self.awaits_more(call)
    }

    /// With no more arguments than the body binds, if there is one.
    #[inline(never)]
    fn whole_call(
        &mut self,
        (d, lv): (DefId, Lenv),
        &row: &DefRow,
        body: Option<Tm>,
        before: Run<'h>,
        &args: &Args<'h>,
    ) -> Next {
        let strict = if body.is_some() {
            self.strict(row, lv.held())
        } else {
            0
        };
        let strict = strict.unbounded_shr(before.len() as u32);
        let mut from = self.sp;
        match args {
            // such a body takes one case: what that does not use is not made
            Args::Terms(env, ts) if body.is_some() && row.chooses() => {
                let aside = |m: &Self, k: usize| {
                    strict.unbounded_shr(k as u32) & 1 == 0
                        && m.terms.var(ts[k]).is_none()
                        && m.terms.loose(ts[k]) > 0
                };
                for (k, &t) in ts.iter().enumerate() {
                    if aside(self, k) {
                        self.put_aside(env, t);
                    }
                }
                let mut at = std::mem::replace(&mut from, self.sp);
                self.frame(lv, [lv.word()].into_iter().chain(before.iter()));
                for k in 0..ts.len() {
                    if aside(self, k) {
                        self.push(Val::unmade_text(ARGUMENT, at));
                        at += 2;
                    } else {
                        self.push_strictly(
                            Args::Terms(env, &ts[k..=k]),
                            strict.unbounded_shr(k as u32),
                        );
                    }
                }
            }
            _ => {
                self.frame(lv, [lv.word()].into_iter().chain(before.iter()));
                self.push_strictly(args, strict);
            }
        }
        let Some(body) = body else {
            return done(self.call(d, lv, self.pushed(from + 1)));
        };
        let from = match row.remembered() {
            true => match self.begin_call(Kind::Call, d.0, row.sym() | self.lv_bit(lv), from) {
                Ok(from) => from,
                Err(known) => return done(known),
            },
            false => from,
        };
        match self.terms.lams(body) {
            (lams, inner) if lams == row.takes.into() => go(Env { top: self.sp, lv }, inner),
            _ => self.beta(
                Env { top: self.sp, lv },
                body,
                Args::Values(self.pushed(from + 1)),
                Mode::Direct,
            ),
        }
    }

    /// The call at so many arguments, which leave `args`.
    #[inline(never)]
    fn function_of(
        &mut self,
        (d, lv): (DefId, Lenv),
        takes: usize,
        before: Run<'h>,
        args: &mut Args<'h>,
    ) -> Val {
        let now;
        (now, *args) = args.split(takes - before.len());
        let f = match now {
            Args::Terms(env, ts @ (&[a] | &[_, a]))
                if before.is_empty() && ts.iter().all(|&t| self.terms.loose(t) == 0) =>
            {
                let texts = u64::from(ts[0].0) << 32 | u64::from(a.0);
                let key = [lv.word().0, env.lv.word().0, d.0.into(), texts];
                if self.methods.get(key) == 0 {
                    let now = self.values(now);
                    let f = self.call(d, lv, now);
                    let f = self.force(f);
                    self.methods.put(key, f.0);
                }
                Val(self.methods.get(key))
            }
            _ => self.inner(Mode::Direct, |m| match before.len() + now.len() {
                0 => done(m.call(d, lv, before)),
                _ => m.direct_call(d, lv, before, now),
            }),
        };
        self.peek(f)
    }

    /// A closure at all its arguments, in the last place of a direct run.
    fn direct_beta(&mut self, f: Val, inner: Tm, args: Args<'h>) -> Next {
        let from = self.sp;
        self.push(f);
        let forced = self
            .forced_by_body(inner, Lenv::of(self.part(f, 0)).held())
            .reverse_bits();
        self.push_strictly(
            args,
            32u32
                .checked_sub(args.len() as u32)
                .map_or(0, |k| forced >> k),
        );
        match self.begin_call(Kind::Memo, self.aux(f), 0, from) {
            Ok(from) => {
                let args = self.pushed(from + 1);
                let (env, _) = self.enter(f);
                self.push_args(Args::Values(args));
                go(
                    Env {
                        top: self.sp,
                        ..env
                    },
                    inner,
                )
            }
            Err(known) => done(known),
        }
    }

    /// A folded call's body at its arguments.
    pub(crate) fn unfold(&mut self, call: Val, mode: Mode) -> Next {
        let (d, parts) = (DefId(self.aux(call)), self.parts(call));
        let lv = Lenv::of(parts.get(0));
        let row = self.shaped(d, lv.held());
        let Some(body) = self.enter_body(row, lv.held()) else {
            let flags = call.flags() & (SYM | META);
            return done(self.make(Kind::Rigid, Tag::Ne, d.0, flags, parts.iter()));
        };
        let takes = usize::from(row.takes);
        if parts.len() > 1 + takes && row.op == 0 {
            let f = self.call(d, lv, parts.from(1).to(takes));
            let f = match mode {
                Mode::Folded => self.step(f),
                _ => self.force(f),
            };
            return self.apply(f, Args::Values(parts.from(1 + takes)), mode);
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
            match now {
                Args::Terms(from, ts) if mode == Mode::Direct => ts.iter().for_each(|&t| {
                    let v = match self.terms.var(t) {
                        Some(x) => self.pass_on(from, x),
                        None => self.later(from, t),
                    };
                    self.push(v);
                }),
                _ => self.push_args(now),
            }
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
                    let cases = mode == Mode::Direct && self.terms.cases(x).is_some();
                    let x = if cases {
                        Val::unmade_text(CASES, x.0 as usize)
                    } else {
                        self.later(env, x)
                    };
                    self.push(x);
                    (f, args) = (body, rest);
                }
                _ => {
                    let f = self.inner(mode, |_| go(env, inner));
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
        self.meter.probe();
        let f = self.peek(f);
        let (header, parts) = (self.header(f), self.words_of(f));
        let (first, rest) = args.split(1);
        let g = match header.kind() {
            Kind::Clo => {
                let (lams, inner) = self.terms.lams(Tm(header.aux()));
                if mode == Mode::Direct && args.len() >= lams as usize {
                    let (now, rest) = args.split(lams as usize);
                    if rest.len() == 0 {
                        return self.direct_beta(f, inner, now);
                    }
                    let f = self.inner(mode, |m| m.direct_beta(f, inner, now));
                    return self.apply(f, rest, mode);
                }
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
                self.inner(mode, |_| go(env, t))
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
            Kind::Thunk | Kind::Put
                if mode == Mode::Folded && (self.is_put_off(f) || self.keeps_its_type(f)) =>
            {
                let args = self.values(args);
                return done(self.mk(Kind::Put, 0, [f].into_iter().chain(args.iter())));
            }
            Kind::Thunk | Kind::Moved | Kind::Put => {
                let f = self.open(f);
                return self.apply(f, args, mode);
            }
            Kind::Call | Kind::Rigid if mode == Mode::Direct && self.takes_more(f) => {
                return self.direct_call(
                    DefId(header.aux()),
                    Lenv::of(parts.get(0)),
                    parts.from(1),
                    args,
                );
            }
            Kind::Elim if mode == Mode::Direct && f.waits() && self.cell(f) == Val::NONE => {
                let on = self.force(parts.get(0));
                // (a step of a recursion is remembered with its arguments; else the function is found once)
                if let Some((c, fields)) = self.as_con(on)
                    && self.con_row(c).takes as usize > fields.len()
                    && self.kind(parts.get(1)) == Kind::Cases
                {
                    return self.elim_on(header.aux(), parts.get(1), parts.from(2), on, args, mode);
                }
                let f = self.force(f);
                return self.apply(f, args, mode);
            }
            _ if mode == Mode::Direct && f.waits() => {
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
                if !f.neutral() {
                    self.ill_typed("what is applied is no function")
                }
                let args = self.values(args);
                let tag = if f.stuck() { Tag::Ne } else { Tag::Flex };
                return done(self.make_of((Kind::App, tag, 0), 0, [f], args));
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
        if matches!(kind, Kind::DataPart | Kind::RecordPart)
            && let (takes, sym) = self.former_row(id, sort)
            && takes == args.len()
        {
            let args = self.values(Args::Terms(env, args));
            let own = self.lv_bit(Lenv::of(front[0])) | sym;
            return done(match *front {
                [lv, sort] => self.make_of((Kind::Data, Tag::Data, id), own, [lv, sort], args),
                _ => self.make_of((Kind::Record, Tag::Obj, id), own, [front[0]], args),
            });
        }
        self.saturate(kind, id, front, Run::EMPTY, Args::Terms(env, args), mode)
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
        let (arity, whole, owner) = match kind {
            Kind::RecordPart => (self.record(RecId(id)).params.len(), Kind::Record, id),
            Kind::PathConPart => {
                let con = self.con_ref(ConId(id));
                let data = self.data(con.data);
                let dims = data.cons[con.at as usize].dims;
                (
                    data.params.len() + (con.fields + dims) as usize,
                    Kind::PathCon,
                    con.data.0,
                )
            }
            _ => {
                let data = self.data(DataId(id));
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
        };
        let (now, rest) = args.split(args.len().min(arity - before.len()));
        let from = self.sp;
        self.push_args(Args::Values(before));
        self.push_args(now);
        let all = self.pushed(from);
        let sym = self.lv_bit(Lenv::of(front[0])) | if self.sym(owner) != 0 { SYM } else { 0 };
        let parts = |run: Run<'h>| front.iter().copied().chain(run.iter());
        if all.len() < arity {
            return done(self.make(kind, Tag::Lam, id, sym, parts(all)));
        }
        match whole {
            Kind::Elim => {
                let shared = arity - 1 - self.data(DataId(id)).sorts[sort()].indices.len();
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
            _ => done(self.make(whole, whole.tag(), id, sym, parts(all))),
        }
    }

    pub fn proj(&mut self, r: Val, label: Name) -> Val {
        let r = match r.tag() == Tag::Cell && self.is_put_off(r) {
            true => r,
            false => self.open(r),
        };
        match r.tag() {
            Tag::Rec => {
                let labels = self.terms.labels(Labels(self.aux(r)));
                match labels.iter().position(|&l| l == label) {
                    Some(k) => self.part(r, k),
                    None => self.ill_typed("what is projected has no such field"),
                }
            }
            Tag::Cell if self.is_put_off(r) => self.mk(Kind::Put, label.0 + 1, [r]),
            _ => {
                if !r.neutral() {
                    self.ill_typed("what is projected is no record")
                }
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

    /// Its codomain at an argument. Behind a hypothesis that does not hold it is stuck, if the face may change what it means.
    pub fn pi_cod(&mut self, pi: Val, arg: Val) -> Val {
        assert!(pi.tag() == Tag::Pi);
        let mark = self.sp;
        let (env, t) = self.enter(pi);
        let Node::Pi(a, mut b) = self.terms.node(t) else {
            unreachable!()
        };
        let inner = self.bind(env, arg);
        if arg == Val::STAR {
            b = self.past_a_hypothesis(env, a, inner, b);
        }
        let b = self.run(inner, b, Mode::Folded);
        self.sp = mark;
        b
    }

    /// The text `b`, as a system on the face of `a` if that may change what it means.
    #[cold]
    pub(crate) fn past_a_hypothesis(&mut self, env: Env, a: Tm, inner: Env, b: Tm) -> Tm {
        let Node::PrfSort(phi) = self.terms.node(a) else {
            return b;
        };
        if self.terms.loose(b) == 0 || matches!(self.terms.node(b), Node::Var(_) | Node::Blank(..))
        {
            return b;
        }
        let named = self.still_names(env, phi);
        if named.is_some_and(|it| it == 0 || it & self.close(Kind::Thunk, inner, b).flags() == 0) {
            return b;
        }
        let phi = self.shift(phi, 1);
        self.out().mk(Node::Sys(&[[phi, b]]))
    }

    /// The variables on which a formula turns. None: it is false.
    fn still_names(&mut self, env: Env, phi: Tm) -> Option<u64> {
        self.deeper();
        let (Node::And(a, b) | Node::Or(a, b)) = self.terms.node(phi) else {
            let it = self.atomic(env, phi);
            return (it != Val::BOT).then_some(it.flags() & ATOMS);
        };
        match (self.terms.node(phi), self.still_names(env, b)) {
            (Node::And(..), b) => Some(b? | self.still_names(env, a)?),
            (_, Some(0)) => Some(0),
            (_, b) => match (self.still_names(env, a), b) {
                (Some(a @ 1..), Some(b)) => Some(a | b),
                (a, b) => a.or(b),
            },
        }
    }
}
