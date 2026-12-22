// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Environments in the heap, and contexts. An environment is a list with one word for equal entries; a link also points to
//! the link whose length is its own less the lowest bit, so that the way to any entry is short.

use crate::cof::Subst;
use crate::eval::Mode;
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{self, Tm};
use crate::value::*;
use crate::view::View;

/// The values of the variables in scope, with the levels and symbols that texts are read under.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Scope {
    /// `NONE`, a link, or a closure, which stands for what it holds
    pub list: Val,
    pub lv: Lenv,
}

impl Scope {
    pub const fn empty(lv: Lenv) -> Scope {
        Scope {
            list: Val::NONE,
            lv,
        }
    }
}

/// What a variable of a context is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Entry {
    Var,
    Let,
    Dim,
    Cof,
    Proof,
    /// a dimension or cofibration to which a face has given a value
    Fixed,
    Dead,
}

/// A context: values and types by level. The variable of level k is the term variable, dimension or cofibration numbered k.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cx {
    pub env: Scope,
    pub(crate) tys: Val,
    /// the values up to the innermost let
    pub lets: Val,
    pub depth: u32,
    /// the level after the last variable that is no let, and the lets up to there
    pub bound: u32,
    inner_lets: Val,
    /// a link of its own for each variable that was bound or defined, whatever has become of it
    pub(crate) born: Val,
    /// no level below this is dead
    alive: u32,
}

impl Cx {
    pub const fn empty(lv: Lenv) -> Cx {
        Cx {
            env: Scope::empty(lv),
            tys: Val::NONE,
            lets: Val::NONE,
            depth: 0,
            bound: 0,
            inner_lets: Val::NONE,
            born: Val::NONE,
            alive: u32::MAX,
        }
    }

    /// Of all its values and types.
    pub fn flags(self) -> u64 {
        self.env.list.flags() | self.tys.flags()
    }

    /// What `lets` is, unless someone has cut it.
    pub fn all_lets(self) -> Val {
        if self.depth > self.bound {
            self.env.list
        } else {
            self.inner_lets
        }
    }

    pub fn held(self) -> Held {
        self.env.lv.held()
    }
}

const LENGTH: u32 = (1 << 24) - 1;
const MANY: u32 = 31;
/// The aux of a `Put` that is [value, type].
pub(crate) const TYPED: u32 = u32::MAX;

impl<'h> Machine<'h> {
    #[inline(always)]
    fn is_link(&self, list: Val) -> bool {
        list.tag() == Tag::Obj && self.kind(list) == Kind::Link
    }

    /// How many entries a list has.
    #[inline]
    pub fn count(&self, list: Val) -> u32 {
        match list {
            Val::NONE => 0,
            _ if self.is_link(list) => self.aux(list) & LENGTH,
            _ => {
                self.assert_kind_in_tests(list, Kind::is_closure);
                (self.terms.loose(Tm(self.aux(list))))
                    .saturating_sub((self.kind(list) == Kind::Line).into())
            }
        }
    }

    /// One more entry.
    #[inline]
    pub(crate) fn link(&mut self, list: Val, v: Val, mark: u32) -> Val {
        let n = self.count(list) + 1;
        assert!(n < LENGTH);
        self.meter.charge(1);
        let mut far = list;
        for _ in 0..n.trailing_zeros() {
            if !self.is_link(far) {
                break;
            }
            far = self.part(far, 2);
        }
        if mark & 7 == 0 {
            let dead = u32::from(v == Val::DEAD || self.has_dead(list));
            return self.mk(Kind::Link, dead << 31 | n, [list, v, far]);
        }
        let other = self.up_to(list, mark & 7 != 1 + Entry::Let as u32);
        self.mk(Kind::Link, mark << 24 | n, [list, v, far, other])
    }

    /// Of a list of values: some entry is dead.
    #[inline]
    pub(crate) fn has_dead(&self, list: Val) -> bool {
        self.is_link(list) && self.aux(list) >> 31 == 1
    }

    /// A place goes on with nothing for so many lets.
    pub(crate) fn without_values(&mut self, list: Val, lets: u32) -> Val {
        self.meter.probe();
        let key = [u64::from(lets), list.0];
        let mut longer = Val(self.blanks.lacking.get(key));
        if longer == Val::NONE {
            // (runs that begin alike share their fronts)
            let front = 1 << (lets - 1).max(1).ilog2();
            longer = match lets {
                ..=8 => (0..lets).fold(list, |list, _| self.link(list, Val::DEAD, 0)),
                _ => {
                    let list = self.without_values(list, front);
                    self.without_values(list, lets - front)
                }
            };
            self.blanks.lacking.put(key, longer.0);
        }
        longer
    }

    /// The levels from `from` on that are no lets, ascending.
    pub fn bound_from(&self, cx: Cx, from: u32) -> Vec<u32> {
        let (mut all, mut tys) = (Vec::new(), self.up_to(cx.tys, false));
        while self.count(tys) > from {
            all.push(self.count(tys) - 1);
            tys = self.up_to(self.part(tys, 0), false);
        }
        all.reverse();
        all
    }

    /// The types up to the last entry that is a let, or is none.
    fn up_to(&self, tys: Val, is_let: bool) -> Val {
        match tys == Val::NONE || (self.class_of(tys) == Entry::Let) == is_let {
            true => tys,
            false => self.part(tys, 3),
        }
    }

    /// The first `n` entries; a closure as it is, if it holds no list of them.
    #[inline]
    pub fn cut(&self, mut list: Val, n: u32) -> Val {
        while list.tag() == Tag::Obj
            && let header = self.header(list)
            && header.kind() == Kind::Link
        {
            let len = header.aux() & LENGTH;
            if len <= n {
                return list;
            }
            list = self.part(list, if len & (len - 1) >= n { 2 } else { 0 });
        }
        match list {
            Val::NONE => list,
            _ if n == 0 => Val::NONE,
            _ => self.cut_closure(list, n),
        }
    }

    #[cold]
    fn cut_closure(&self, clo: Val, n: u32) -> Val {
        self.meter.probe();
        match self.terms.rooted(self.text_in(clo)) && n <= self.count(self.part(clo, 1)) {
            true => self.cut(self.part(clo, 1), n),
            false => clo,
        }
    }

    /// Entry `n − 1` of a list that has been cut to `n`.
    #[inline]
    pub(crate) fn last(&self, list: Val, n: u32) -> Val {
        match self.is_link(list) {
            true => self.part(list, 1),
            false => self.held_at(list, self.count(list) - n),
        }
    }

    /// The list with `f` of each entry, from the first on whose flags meet `dom`.
    pub fn map_list(
        &mut self,
        mut list: Val,
        (dom, of_lists): (u64, bool),
        f: &mut dyn FnMut(&mut Self, Val) -> Val,
    ) -> Val {
        let mut links = Vec::new();
        while self.is_link(list) && list.flags() & dom != 0 {
            // (of a long list the front is asked for as a whole, so that lists that share it share the work)
            if of_lists && !links.is_empty() && self.count(list).is_multiple_of(32) {
                list = f(self, list);
                break;
            }
            self.meter.walk(1);
            links.push(list);
            list = self.part(list, 0);
        }
        if !self.is_link(list) && list != Val::NONE {
            let (kind, parts) = (self.kind(list), self.parts(list));
            let held = parts.from(1).iter().map(|x| f(self, x));
            let all = Vec::from_iter([parts.get(0)].into_iter().chain(held));
            let own = list.flags() & (META | SYM);
            list = self.make(kind, kind.tag(), self.aux(list), own, all);
        }
        for old in links.into_iter().rev() {
            let v = f(self, self.part(old, 1));
            list = self.link(list, v, self.aux(old) >> 24);
        }
        list
    }

    /// The last entries of a list, and its front of a round length.
    pub(crate) fn last_of(&self, mut list: Val) -> Vec<Val> {
        let mut all = Vec::new();
        while self.is_link(list) && (all.is_empty() || !self.count(list).is_multiple_of(32)) {
            all.push(self.part(list, 1));
            list = self.part(list, 0);
        }
        all.push(list);
        all
    }

    /// The longest front that two lists have in common.
    pub fn common(&self, a: Val, b: Val) -> Val {
        let n = self.count(a).min(self.count(b));
        let (mut a, mut b) = (self.cut(a, n), self.cut(b, n));
        while a != b && self.is_link(a) && self.is_link(b) {
            let k = if self.part(a, 2) == self.part(b, 2) {
                0
            } else {
                2
            };
            (a, b) = (self.part(a, k), self.part(b, k));
        }
        if a == b { a } else { Val::NONE }
    }

    /// The entries from level `from` on, the oldest first.
    pub fn entries_from(&self, mut list: Val, from: u32) -> Vec<Val> {
        let mut all = Vec::new();
        for n in (from + 1..=self.count(list)).rev() {
            list = self.cut(list, n);
            all.push(self.last(list, n));
        }
        all.reverse();
        all
    }

    pub fn push_on(&mut self, at: Scope, v: Val) -> Scope {
        let list = self.link(at.list, v, 0);
        Scope { list, ..at }
    }

    pub fn push_all(&mut self, at: Scope, vs: impl IntoIterator<Item = Val>) -> Scope {
        vs.into_iter().fold(at, |at, v| self.push_on(at, v))
    }

    /// The value at a de Bruijn level; `NONE` where a closure holds none.
    #[inline]
    pub fn at_level(&self, at: Scope, level: u32) -> Val {
        self.last(self.cut(at.list, level + 1), level + 1)
    }

    /// The same at an index.
    #[inline]
    pub fn at_index(&self, at: Scope, ix: u32) -> Val {
        self.at_level(at, self.count(at.list) - 1 - ix)
    }

    /// What a closure (Π, λ, record or extension type, cases, thunk, line) holds, for the parts of its text.
    #[inline]
    #[track_caller]
    pub fn scope_of(&self, clo: Val) -> Scope {
        self.assert_kind_in_tests(clo, Kind::is_closure);
        let (t, lv) = (Tm(self.aux(clo)), Lenv::of(self.part(clo, 0)));
        let whole = self.terms.rooted(t) && self.count(self.part(clo, 1)) == self.count(clo);
        let list = if whole { self.part(clo, 1) } else { clo };
        Scope { list, lv }
    }

    pub fn subst_scope(&mut self, at: Scope, s: Subst) -> Scope {
        let list = match self.is_link(at.list) || at.list.flags() & s.dom == 0 {
            true => self.subst(at.list, s),
            false => self.map_list(at.list, (s.dom, false), &mut |m, x| m.subst(x, s)),
        };
        let lv = self.subst_lv(at.lv, s);
        Scope { list, lv }
    }

    /// A frame in which `t` finds its variables: `more`, the innermost last, under `at`. Whoever asks puts `sp` back.
    #[inline]
    fn laid(&mut self, at: Scope, more: &[Val], t: Tm, under: bool) -> Env {
        let (k, n) = (more.len() as u32, self.count(at.list));
        if self.terms.rooted(t) {
            let all = self.terms.loose(t) - u32::from(under);
            assert!(all == 0 || all == n + k, "a blank out of its depth");
            let list = if all == 0 { Val::NONE } else { at.list };
            let env = self.lay_rooted(t, under, at.lv, list, k, |_, _, _| Val::NONE);
            let slots = (env.top - all.min(k) as usize..env.top).rev();
            (slots.zip(more.iter().rev())).for_each(|(at, v)| self.slot(at).set(v.0));
            return env;
        }
        let list = std::cell::Cell::new(at.list);
        self.lay(t, under, at.lv, |m, _, x| match x.checked_sub(k) {
            None => more[(k - 1 - x) as usize],
            Some(x) => {
                list.set(m.cut(list.get(), n - x));
                let v = m.last(list.get(), n - x);
                m.peek_blank(v)
            }
        })
    }

    /// The value of a term, with calls folded.
    #[inline]
    pub fn eval_in(&mut self, at: Scope, t: Tm) -> Val {
        self.eval_with(at, &[], t)
    }

    /// The same under further variables, the innermost last.
    pub fn eval_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
        if let Some(x) = self.terms.var(t) {
            let v = match x.checked_sub(more.len() as u32) {
                None => more[more.len() - 1 - x as usize],
                Some(x) => self.at_index(at, x),
            };
            return self.peek(v);
        }
        if self.terms.loose(t) == 0 && !self.terms.rooted(t) {
            let v = self.closed(at.lv, t);
            return self.peek(v);
        }
        let mark = self.sp;
        let env = self.laid(at, more, t, false);
        let v = self.run(env, t, Mode::Folded);
        self.sp = mark;
        v
    }

    /// The value, or a cell for it where that costs less.
    #[inline]
    pub fn later_in(&mut self, at: Scope, t: Tm) -> Val {
        self.later_with(at, &[], t)
    }

    pub fn later_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
        if self.terms.var(t).is_some() {
            return self.eval_with(at, more, t);
        }
        if self.terms.loose(t) > 0 || self.terms.rooted(t) {
            return self.in_frame(at, more, t, false, Self::later);
        }
        // (a closed text is one value, however long ago it was met)
        let key = [
            Self::trim(at.lv, self.terms.flags(t)).word().0,
            2 << 32 | u64::from(t.0),
        ];
        if self.closed_values.get(key) == Val::NONE.0 {
            let v = self.in_frame(at, &[], t, false, Self::later);
            self.closed_values.put(key, v.0);
        }
        Val(self.closed_values.get(key))
    }

    /// A cell for the value, whatever it would cost.
    pub fn put_off_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
        self.in_frame(at, more, t, false, |m, env, t| m.close(Kind::Thunk, env, t))
    }

    /// A cell for the value, but for a variable.
    pub(crate) fn put_off_in(&mut self, at: Scope, t: Tm) -> Val {
        match self.terms.var(t) {
            Some(x) => self.at_index(at, x),
            None => self.in_frame(at, &[], t, false, |m, env, t| m.close(Kind::Thunk, env, t)),
        }
    }

    /// The function of a dimension whose body is `t`.
    pub fn line_in(&mut self, at: Scope, t: Tm) -> Val {
        self.in_frame(at, &[], t, true, Self::short_line)
    }

    /// A partial element: `t` is evaluated when it is applied to the proof.
    pub fn delay_in(&mut self, at: Scope, t: Tm) -> Val {
        self.in_frame(at, &[], t, false, Self::delay)
    }

    /// A dimension or a cofibration.
    pub fn atomic_in(&mut self, at: Scope, t: Tm) -> Val {
        self.in_frame(at, &[], t, false, Self::atomic)
    }

    #[inline]
    fn in_frame(
        &mut self,
        at: Scope,
        more: &[Val],
        t: Tm,
        under: bool,
        f: fn(&mut Self, Env, Tm) -> Val,
    ) -> Val {
        let mark = self.sp;
        let env = self.laid(at, more, t, under);
        let v = f(self, env, t);
        self.sp = mark;
        v
    }

    fn extended(&mut self, cx: Cx, kind: Entry, ty: Val, v: Val) -> Cx {
        self.extended_so(cx, (kind, self.by_identity), ty, v)
    }

    fn extended_so(&mut self, cx: Cx, (kind, again): (Entry, bool), ty: Val, v: Val) -> Cx {
        // (numbers from there on are for variables that stand in no context)
        if cx.depth >= 1 << 20 {
            limit(Limit::Ids)
        }
        let ty = self.kept_for(cx, ty, Val::NONE, None);
        let binder = match kind {
            Entry::Var if !again => self.binder_of(v),
            _ => self.new_binder(),
        };
        let cube = (self.of_the_cube(cx.tys) + u32::from(kind >= Entry::Dim)).min(MANY);
        Cx {
            env: self.push_on(cx.env, v),
            tys: self.link(cx.tys, ty, cube << 3 | (1 + kind as u32)),
            born: self.link(cx.born, Val::nat(binder.into()), 0),
            depth: cx.depth + 1,
            ..cx
        }
    }

    /// How many entries of a list of types are of the cube, or `MANY`.
    fn of_the_cube(&self, tys: Val) -> u32 {
        if tys == Val::NONE {
            0
        } else {
            self.aux(tys) >> 27
        }
    }

    pub(crate) fn class_of(&self, tys: Val) -> Entry {
        use Entry::*;
        [Dead, Var, Let, Dim, Cof, Proof][(self.aux(tys) >> 24 & 7) as usize]
    }

    /// The levels of the dimensions, cofibrations and proofs, the innermost first.
    pub fn cube_levels(&self, cx: Cx) -> impl Iterator<Item = u32> {
        let mut tys = cx.tys;
        std::iter::from_fn(move || {
            let count = Some(self.of_the_cube(tys)).filter(|&n| n > 0)?;
            while self.class_of(tys) < Entry::Dim {
                let far = self.part(tys, 2);
                let skips = count < MANY && self.of_the_cube(far) == count;
                tys = if skips { far } else { self.part(tys, 0) };
            }
            tys = self.part(tys, 0);
            Some(self.count(tys))
        })
    }

    /// The variable of this level whose type is `ty`, 𝕀, 𝔽 or a sort of proofs.
    pub fn variable(&mut self, level: u32, ty: Val) -> (Entry, Val) {
        match ty {
            Val::INTERVAL => (Entry::Dim, Val::dim(level)),
            Val::COF_SORT => (Entry::Cof, Val::cof_var(level)),
            _ if self.kind_of(ty) == Some(Kind::ProofSort) => (Entry::Proof, Val::STAR),
            _ => (Entry::Var, self.var(level as usize, ty)),
        }
    }

    /// The same for a binder that a reading goes under.
    pub fn read_variable(&mut self, level: u32, ty: Val) -> (Entry, Val) {
        match self.variable(level, ty) {
            (Entry::Var, _) => (Entry::Var, self.read_var(level, ty)),
            other => other,
        }
    }

    /// The same variable each time that this context gets one of this type, and no other's.
    fn variable_again(&mut self, cx: Cx, ty: Val) -> (Entry, Val) {
        let (kind, x) = self.variable(cx.depth, ty);
        if kind != Entry::Var {
            return (kind, x);
        }
        let key = [cx.env.list.0 | 1, ty.0];
        if self.again.get(key) <= self.again_since.into() {
            let binder = self.new_binder();
            self.again.put(key, binder.into());
        }
        (
            kind,
            self.var_of(cx.depth as usize, ty, self.again.get(key) as u32),
        )
    }

    /// From here on no context gets a variable again that it has had.
    pub fn binds_anew(&mut self) {
        self.again_since = self.new_binder();
    }

    /// The same, and like no other.
    pub fn fresh_variable(&mut self, level: u32, ty: Val) -> (Entry, Val) {
        match ty {
            Val::INTERVAL | Val::COF_SORT => {
                let binder = self.new_binder();
                let atom = self.opened_once(binder, level);
                self.variable(atom, ty)
            }
            _ if self.kind_of(ty) == Some(Kind::ProofSort) => (Entry::Proof, Val::STAR),
            _ => (Entry::Var, self.fresh_var(level, ty)),
        }
    }

    /// One more variable, of any class. Of a proof nothing is assumed: see `under`.
    pub fn assume(&mut self, cx: Cx, ty: Val) -> (Cx, Val) {
        self.assume_so(cx, ty, self.by_identity)
    }

    /// `again`: the one that this context has got for this type.
    pub fn assume_so(&mut self, cx: Cx, ty: Val, again: bool) -> (Cx, Val) {
        let (kind, x) = match ty {
            Val::INTERVAL | Val::COF_SORT => self.variable(cx.depth, ty),
            _ if again => self.variable_again(cx, ty),
            _ => self.fresh_variable(cx.depth, ty),
        };
        let mut inner = self.extended_so(cx, (kind, again), ty, x);
        (inner.bound, inner.inner_lets) = (inner.depth, cx.lets);
        (inner, x)
    }

    /// One more variable, with its value; read-back writes the variable for it.
    pub fn define(&mut self, cx: Cx, ty: Val, v: Val) -> Cx {
        let v = self.kept_for(cx, v, ty, None);
        let v = self.typed(v, ty);
        let mut inner = self.extended(cx, Entry::Let, ty, v);
        inner.lets = inner.env.list;
        self.is_let(v, cx.depth);
        inner
    }

    pub(crate) fn tells_its_type(&self, v: Val) -> bool {
        match v.tag() {
            Tag::Con | Tag::Lam | Tag::Rec => false,
            Tag::Obj => matches!(self.kind(v), Kind::Record | Kind::RecTy | Kind::Ext),
            Tag::Cell => self.kind(v) != Kind::Thunk || self.infers(Tm(self.aux(v))),
            _ => true,
        }
    }

    pub(crate) fn keeps_its_type(&self, v: Val) -> bool {
        v.tag() == Tag::Cell && self.aux(v) == TYPED && self.kind(v) == Kind::Put
    }

    /// It is one word wherever it is written.
    pub(crate) fn is_an_atom(&self, v: Val) -> bool {
        match self.view(v) {
            View::Data(.., args) | View::Record(.., args) => args.is_empty(),
            View::Call(.., args) | View::Rigid(.., args) => args.is_empty(),
            _ => matches!(v.tag(), Tag::Nat | Tag::Con0 | Tag::Lit),
        }
    }

    /// A cell for a value that does not tell its type, so that it is taken for no let of another type.
    pub fn typed(&mut self, v: Val, ty: Val) -> Val {
        let atom = self.names_atoms && ty.tag() != Tag::Pi && self.is_an_atom(v);
        // (a constructor with no field is one word at all parameters, indices and levels)
        let plain = || matches!(self.view(ty), View::Data(d, .., args) if args.is_empty() && self.data(d).levels == 0);
        if self.tells_its_type(v) && !atom && (v.tag() != Tag::Con0 || plain()) {
            return v;
        }
        self.with_its_type(v, ty)
    }

    pub(crate) fn with_its_type(&mut self, v: Val, ty: Val) -> Val {
        let cell = self.mk(Kind::Put, TYPED, [v, ty]);
        self.set_cell(cell, v);
        // (these are written with the parts of their types)
        let written = matches!(self.kind_of(v), Some(Kind::VIn | Kind::Box));
        let flags = if written { cell.flags() } else { v.flags() };
        Val::object(cell.payload(), Tag::Cell, flags)
    }

    pub fn value_at(&mut self, cx: Cx, level: u32) -> Val {
        let v = self.at_level(cx.env, level);
        self.peek(v)
    }

    /// One word for the types of the first `n` variables.
    pub fn types_of_the_first(&self, cx: Cx, n: u32) -> Val {
        self.cut(cx.tys, n)
    }

    pub fn type_at(&self, cx: Cx, level: u32) -> Val {
        self.part(self.cut(cx.tys, level + 1), 1)
    }

    pub fn entry_at(&self, cx: Cx, level: u32) -> Entry {
        use Entry::*;
        let kind = self.class_of(self.cut(cx.tys, level + 1));
        match (kind, self.at_level(cx.env, level)) {
            (_, Val::DEAD) => Dead,
            (Dim, v) if v != Val::dim(level) => Fixed,
            (Cof, v) if v != Val::cof_var(level) => Fixed,
            _ => kind,
        }
    }

    /// Kind, type and value of each entry, in one walk.
    pub fn all_entries(&self, mut cx: Cx) -> Vec<(Entry, Val, Val)> {
        let mut all = Vec::from_iter((0..cx.depth).rev().map(|l| {
            (cx.tys, cx.env.list) = (self.cut(cx.tys, l + 1), self.cut(cx.env.list, l + 1));
            let value = self.at_level(cx.env, l);
            (self.entry_at(cx, l), self.type_at(cx, l), value)
        }));
        all.reverse();
        all
    }

    /// `entry_at` of levels that ascend.
    pub fn entries_at(&self, cx: Cx, levels: impl DoubleEndedIterator<Item = u32>) -> Vec<Entry> {
        let mut outer = cx;
        let each = |l: u32| {
            (outer.tys, outer.env.list) =
                (self.cut(outer.tys, l + 1), self.cut(outer.env.list, l + 1));
            self.entry_at(outer, l)
        };
        let mut all = Vec::from_iter(levels.rev().map(each));
        all.reverse();
        all
    }

    /// The first `depth` variables.
    pub fn outer(&self, cx: Cx, depth: u32) -> Cx {
        let (list, tys) = (self.cut(cx.env.list, depth), self.cut(cx.tys, depth));
        let (mut bound, mut inner_lets) = (cx.bound, cx.inner_lets);
        if depth < bound {
            let last = self.up_to(tys, false);
            bound = self.count(last);
            if self.count(inner_lets) >= bound {
                inner_lets = self.cut(list, self.count(self.up_to(last, true)));
            }
        }
        Cx {
            env: Scope { list, ..cx.env },
            tys,
            lets: if depth > bound { list } else { inner_lets },
            depth,
            bound,
            inner_lets,
            born: self.cut(cx.born, depth),
            alive: cx.alive,
        }
    }

    /// The context with `f` of each value and type that has one of these flags.
    pub fn map_cx(&mut self, cx: Cx, dom: u64, f: &mut dyn FnMut(&mut Self, Val) -> Val) -> Cx {
        let (list, tys) = (
            self.map_list(cx.env.list, (dom, false), f),
            self.map_list(cx.tys, (dom, false), f),
        );
        let env = Scope { list, ..cx.env };
        self.relet(Cx { env, tys, ..cx }, cx)
    }

    /// The lets of a context whose values have changed from those of `old`.
    fn relet(&mut self, mut cx: Cx, old: Cx) -> Cx {
        cx.lets = self.cut(cx.env.list, self.count(old.lets));
        cx.inner_lets = self.cut(cx.env.list, self.count(old.inner_lets));
        let (mut new, mut was) = (cx.lets, old.lets);
        let mut tys = self.cut(cx.tys, self.count(new));
        while new != was {
            if self.class_of(tys) == Entry::Let {
                let (v, n) = (self.part(new, 1), self.count(new));
                if v != self.part(was, 1) && self.is_the_let(v, n) {
                    break;
                }
                self.is_let(v, n - 1);
            }
            [new, was, tys] = [new, was, tys].map(|it| self.part(it, 0));
        }
        cx
    }

    /// Under the solution of a face, or with more symbols held.
    pub fn under(&mut self, cx: Cx, s: Subst) -> Cx {
        let (env, tys) = (self.subst_scope(cx.env, s), self.subst(cx.tys, s));
        self.relet(Cx { env, tys, ..cx }, cx)
    }

    /// The substitution that makes these symbols hold.
    pub fn holding(&mut self, held: Held) -> Subst {
        self.substitution(&mut [], held)
    }

    /// The list with `DEAD` at these levels, which ascend.
    pub(crate) fn deaden(&mut self, list: Val, dead: &[u32]) -> Val {
        let live = |m: &Self, &l: &u32| m.last(m.cut(list, l + 1), l + 1) != Val::DEAD;
        let Some(k) = dead.iter().position(|l| live(self, l)) else {
            return list;
        };
        let (mut all, from) = (self.entries_from(list, dead[k]), dead[k]);
        self.meter.walk(all.len() as u64);
        dead[k..]
            .iter()
            .for_each(|&l| all[(l - from) as usize] = Val::DEAD);
        (all.into_iter()).fold(self.cut(list, from), |list, v| self.link(list, v, 0))
    }

    /// The context in which the variable of this level has another type, which converts.
    pub fn retyped(&mut self, cx: Cx, level: u32, ty: Val) -> Cx {
        let mut next = cx.depth;
        let (mut links, mut tys) = (Vec::new(), cx.tys);
        while next > level {
            links.push(tys);
            (tys, next) = (self.part(tys, 0), next - 1);
        }
        for old in links.into_iter().rev() {
            let it = if next == level { ty } else { self.part(old, 1) };
            (tys, next) = (self.link(tys, it, self.aux(old) >> 24), next + 1);
        }
        Cx { tys, ..cx }
    }

    /// The context with these levels, which ascend, dead.
    pub fn restate(&mut self, cx: Cx, dead: &[u32]) -> Cx {
        let list = self.deaden(cx.env.list, dead);
        let (env, alive) = (Scope { list, ..cx.env }, dead.first().copied());
        let alive = alive.map_or(cx.alive, |l| l.min(cx.alive));
        self.relet(Cx { env, alive, ..cx }, cx)
    }

    /// The same, over the front that it has in common with an earlier one: `was` with those levels dead is `became`.
    pub fn restate_beside(
        &mut self,
        cx: Cx,
        dead: &[u32],
        (was, those, became): (Cx, &[u32], Cx),
    ) -> Cx {
        let k = dead.iter().zip(those).take_while(|it| it.0 == it.1).count();
        let apart = [dead.get(k), those.get(k)].into_iter().flatten();
        let most = apart.fold(cx.depth.min(was.depth), |most, &l| most.min(l));
        let shares = |m: &Self, n| m.cut(cx.env.list, n) == m.cut(was.env.list, n);
        let first = dead.first().filter(|&&l| l < most && shares(self, l + 1));
        let Some((mut same, mut other)) = first.map(|l| (l + 1, most + 1)) else {
            return self.restate(cx, dead);
        };
        while same + 1 < other {
            let half = same + (other - same) / 2;
            *(if shares(self, half) {
                &mut same
            } else {
                &mut other
            }) = half;
        }
        let (rest, front) = (
            self.entries_from(cx.env.list, same),
            self.cut(became.env.list, same),
        );
        self.meter.walk(rest.len() as u64);
        let mut dead_there = dead[dead.partition_point(|&l| l < same)..]
            .iter()
            .peekable();
        let list = (same..).zip(rest).fold(front, |list, (l, v)| {
            let v = dead_there.next_if_eq(&&l).map_or(v, |_| Val::DEAD);
            self.link(list, v, 0)
        });
        let alive = dead.first().map_or(cx.alive, |&l| l.min(cx.alive));
        let env = Scope { list, ..cx.env };
        self.relet(Cx { env, alive, ..cx }, cx)
    }

    /// The levels that are dead, ascending.
    pub(crate) fn dead_in(&self, cx: Cx) -> Vec<u32> {
        let from = cx.alive.min(cx.depth);
        let all = (from..).zip(self.entries_from(cx.env.list, from));
        Vec::from_iter(all.filter(|it| it.1 == Val::DEAD).map(|it| it.0))
    }

    /// The context with a variable in the place of what is dead, for a text that may hand it on.
    pub(crate) fn revived(&mut self, cx: Cx) -> Cx {
        if cx.alive >= cx.depth {
            return cx;
        }
        let (mut list, alive) = (self.cut(cx.env.list, cx.alive), u32::MAX);
        for (l, v) in (cx.alive..).zip(self.entries_from(cx.env.list, cx.alive)) {
            let v = match v {
                Val::DEAD if self.class_of(self.cut(cx.tys, l + 1)) <= Entry::Let => {
                    self.fresh_var(l, self.type_at(cx, l))
                }
                Val::DEAD => self.variable(l, self.type_at(cx, l)).1,
                v => v,
            };
            list = self.link(list, v, 0);
        }
        let env = Scope { list, ..cx.env };
        self.relet(Cx { env, alive, ..cx }, cx)
    }

    /// What a blank or a closure over blanks keeps of the levels and symbols.
    pub(crate) fn for_blank(lv: Lenv) -> Lenv {
        Self::trim(lv, term::LEVEL | term::SYM)
    }
}
