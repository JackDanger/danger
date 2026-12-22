// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing context of what is shown, over the elaborator's values, and the head forms that words go by.

use crate::pvec::PVec;
pub(crate) use crate::values::read::Reader;
use crate::values::read::{A_STEP, METAS};
pub(crate) use crate::values::read::{How, Q, Unfolding};
pub(crate) use crate::values::walk::Clause;
use antt_terms::syntax::{ConRef, DefId, LevelArgs, MetaId, Name, RecordId, SortRef, Tm, TmId};
pub(crate) use antt_terms::value::Lvl;
use antt_values::{self as new, Entry, FIELDS, Held, Kind, Lenv, Subst};
pub(crate) use antt_values::{Scope as Env, Val, View as Form};

#[derive(Clone)]
pub struct KCxt {
    cx: new::Cx,
    /// the same entries, with no face put in
    plain: Env,
    names: PVec<Name>,
    first_of_the_cube: Option<u32>,
    /// how many dimensions and cofibrations it binds
    of_the_cube: u32,
    theory: Theory,
}

/// What has been assumed.
#[derive(Clone, Default)]
pub struct Theory {
    /// in turn
    faces: PVec<Subst>,
    /// all that hold
    symbols: std::rc::Rc<crate::hash::Set<DefId>>,
}

impl PartialEq for Theory {
    fn eq(&self, other: &Theory) -> bool {
        self.faces.iter().eq(other.faces.iter())
    }
}

impl Theory {
    pub fn holds(&self, symbol: DefId) -> bool {
        self.symbols.contains(&symbol)
    }

    /// The same for two that assume the same.
    pub fn digest(&self, st: &Reader<'_, '_>) -> u64 {
        let mut all = std::collections::BTreeMap::new();
        for &s in self.faces.iter() {
            all.values_mut().for_each(|to: &mut u64| {
                let level = match st.m.view(Val(*to)) {
                    Form::Dim(l) => Some(l),
                    _ => None,
                };
                *to =
                    st.m.entries(s)
                        .find(|it| Some(it.0) == level)
                        .map_or(*to, |it| it.1.0);
            });
            all.extend(st.m.entries(s).map(|(x, to)| (x, to.0)));
        }
        super::meta::digest_of((all, Vec::from_iter(self.symbols.sorted())))
    }

    pub fn holds_a_symbol(&self) -> bool {
        !self.symbols.is_empty()
    }

    /// A value of a context around, as it is under these faces.
    pub fn put(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
        // (not the symbols: a value that they are put into is another than the one that a `let` holds)
        let of_the_cube = |s: &&Subst| st.m.entries(**s).next().is_some();
        let faces = Vec::from_iter(self.faces.iter().filter(of_the_cube).copied());
        faces.into_iter().fold(v, |v, s| st.m.subst(v, s))
    }

    /// The same, to be computed with: the symbols hold too.
    pub fn put_all(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
        self.faces.iter().fold(v, |v, s| st.m.subst(v, *s))
    }

    /// Whether `here` holds all that this holds, which names no variable from the level `shared` on.
    pub fn holds_in(&self, st: &Reader<'_, '_>, here: &Theory, shared: u32) -> bool {
        let image = |x: Val| {
            let put = |x: Val, &s| match st.m.view(x) {
                Form::Dim(l) | Form::CofVar(l) => {
                    st.m.entries(s).find(|it| it.0 == l).map_or(x, |it| it.1)
                }
                _ => x,
            };
            here.faces.iter().fold(x, put)
        };
        let holds = |(x, to): (u32, Val)| match st.m.view(to) {
            Form::Top => x < shared && image(Val::cof_var(x)) == to,
            Form::Dim(y) if y >= shared => false,
            _ => x < shared && image(Val::dim(x)) == image(to),
        };
        self.faces.iter().all(|&s| st.m.entries(s).all(holds))
            && !self.symbols.any(|it| !here.holds(*it))
    }
}

/// What an entry of an environment is a variable or a value of.
pub fn kind_of(st: &Reader<'_, '_>, entry: Val) -> crate::elab::LevelKind {
    use crate::elab::LevelKind::*;
    match st.peek(entry) {
        Val::STAR => Prf,
        it if it.tag() == new::Tag::Dim => Dim,
        it if st.m.is_cof(it) => Cof,
        _ => Term,
    }
}

impl crate::elab::termmap::Steps for Reader<'_, '_> {
    fn step(&mut self) {
        Reader::step(self);
    }

    fn probe(&mut self) {
        self.probe_stack();
    }
}

#[derive(Clone, Copy)]
pub struct Bound {
    pub name: Name,
    pub ty: Val,
}

/// What a type is a type of.
pub enum Sort {
    Kan,
    Pre,
    Binder,
}

const DEAR: &str = "ResourceLimit";

impl KCxt {
    pub fn empty() -> KCxt {
        let cx = new::Cx::empty(Lenv::NONE);
        let (names, theory) = Default::default();
        KCxt {
            cx,
            plain: cx.env,
            first_of_the_cube: None,
            of_the_cube: 0,
            names,
            theory,
        }
    }

    pub fn theory(&self) -> &Theory {
        &self.theory
    }

    /// The level of the first dimension or cofibration.
    pub fn first_of_the_cube(&self) -> Option<u32> {
        self.first_of_the_cube
    }

    pub fn lvl(&self) -> Lvl {
        Lvl(self.cx.depth)
    }

    pub fn env(&self) -> Env {
        self.cx.env
    }

    pub fn q(&self) -> Q {
        Q::new(self.cx.depth)
    }

    pub fn held(&self) -> Held {
        self.cx.held()
    }

    pub fn lookup(&self, st: &Reader<'_, '_>, index: u32) -> Option<Bound> {
        let level = self.cx.depth.checked_sub(index + 1)?;
        let (name, ty) = (self.names[level as usize], st.m.type_at(self.cx, level));
        Some(Bound { name, ty })
    }

    pub fn value(&self, st: &Reader<'_, '_>, index: u32) -> Val {
        st.m.at_index(self.cx.env, index)
    }

    /// What the entry at this level is defined as.
    pub fn definition(&self, st: &Reader<'_, '_>, level: u32) -> Option<Val> {
        let is = level < self.cx.depth && matches!(st.m.entry_at(self.cx, level), Entry::Let);
        is.then(|| st.m.at_level(self.cx.env, level))
    }

    fn with(&self, st: &mut Reader<'_, '_>, cx: new::Cx, name: Name) -> KCxt {
        let (mut names, x) = (self.names.clone(), st.m.at_index(cx.env, 0));
        names.push(name);
        let cube = x.tag() == new::Tag::Dim || st.m.is_cof(x);
        KCxt {
            cx,
            plain: st.m.push_on(self.plain, x),
            first_of_the_cube: (self.first_of_the_cube).or(cube.then_some(self.cx.depth)),
            of_the_cube: self.of_the_cube + u32::from(cube),
            names,
            theory: self.theory.clone(),
        }
    }

    pub fn entries(&self) -> new::Cx {
        self.cx
    }

    /// `Val::NONE`: its type is not known.
    pub fn bind(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val) -> KCxt {
        let sort = st.force(ty).v;
        let binder = sort == Val::INTERVAL || sort == Val::COF_SORT;
        let binder = binder || st.m.kind_of(sort) == Some(Kind::ProofSort);
        let cx = st.m.assume(self.cx, if binder { sort } else { ty }).0;
        self.with(st, cx, name)
    }

    pub fn define(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val, v: Val) -> KCxt {
        let cx = st.m.define(self.cx, ty, v);
        self.with(st, cx, name)
    }

    pub fn eval(&self, st: &mut Reader<'_, '_>, t: TmId) -> Val {
        st.eval(self.cx.env, t)
    }

    pub fn lazy(&self, st: &mut Reader<'_, '_>, t: TmId) -> Val {
        st.later(self.cx.env, t)
    }

    /// With calls and solved metavariables folded, as a graph.
    pub fn quote(&self, st: &mut Reader<'_, '_>, v: Val) -> TmId {
        st.quote_as_a_graph(self.q(), v, Unfolding::Nothing.into())
    }

    pub fn infer(&self, st: &mut Reader<'_, '_>, t: TmId) -> Result<Val, &'static str> {
        let (cx, t) = st.taken_in(self.cx, t);
        let found = st.in_a_share(|st| st.m.infer_in(cx, t).map_err(|no| no.0));
        found.unwrap_or(Err(DEAR))
    }

    pub fn check(&self, st: &mut Reader<'_, '_>, t: TmId, ty: Val) -> Result<(), &'static str> {
        let (cx, t) = st.taken_in(self.cx, t);
        let found = st.in_a_share(|st| st.m.check_in(cx, t, ty).map_err(|no| no.0));
        found.unwrap_or(Err(DEAR))
    }

    pub fn check_sort(&self, st: &mut Reader<'_, '_>, t: TmId) -> Result<Sort, &'static str> {
        let (cx, t) = st.taken_in(self.cx, t);
        let found = st.in_a_share(|st| st.m.sort_in(cx, t).map_err(|no| no.0));
        Ok(match found.unwrap_or(Err(DEAR))? {
            new::Sort::Kan(_) => Sort::Kan,
            new::Sort::Pre => Sort::Pre,
            new::Sort::Binder => Sort::Binder,
            new::Sort::Open(_) => return Err("CannotInfer"),
        })
    }

    /// What the rules refuse of `t`, which holds no metavariable, at `ty` or as a type.
    pub fn denied(
        &self,
        st: &mut Reader<'_, '_>,
        levels: &[std::sync::Arc<str>],
        t: TmId,
        ty: Option<Val>,
    ) -> Option<antt_terms::Error> {
        let (cx, names) = (
            st.taken_in(self.cx, t).0,
            Vec::from_iter(self.names.iter().copied()),
        );
        let ty = ty.map(|it| st.solved(it));
        st.denied((cx, &names, levels), t, ty).err()?
    }

    pub fn conv_tp(&self, st: &mut Reader<'_, '_>, a: Val, b: Val) -> bool {
        self.conv_at(st, Val::NONE, a, b)
    }

    pub fn conv_at(&self, st: &mut Reader<'_, '_>, ty: Val, a: Val, b: Val) -> bool {
        let [ty, a, b] = [ty, a, b].map(|v| {
            let v = self.here(st, v);
            st.solved(v)
        });
        let depth = self.cx.depth as usize;
        st.in_a_share(|st| st.m.conv(depth, ty, a, b)) == Some(true)
    }

    // Faces.

    /// A value of a context around, or of this one with no face put in, as it is here.
    pub fn here(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
        self.theory.put(st, v)
    }

    fn face_here(&self, st: &mut Reader<'_, '_>, face: Val) -> Val {
        let face = (self.theory.faces.iter()).fold(face, |face, &s| st.m.subst(face, s));
        st.m.force(face)
    }

    pub fn entails(&self, st: &mut Reader<'_, '_>, face: Val) -> bool {
        let face = self.face_here(st, face);
        st.m.entails(Val::TOP, face)
    }

    pub fn under(&self, st: &mut Reader<'_, '_>, s: Subst) -> KCxt {
        let (mut theory, held) = (self.theory.clone(), st.m.held_by(s));
        theory.faces.push(s);
        let mut more = Vec::from_iter(st.m.greatest(held).map(|p| st.def(new::DefId(p.0))));
        while let Some(symbol) = more.pop() {
            #[expect(
                clippy::disallowed_methods,
                clippy::disallowed_fields,
                reason = "the machine has read the bounds"
            )]
            if std::rc::Rc::make_mut(&mut theory.symbols).insert(symbol) {
                let bound = st.g.def(symbol).and_then(|it| it.body.held());
                more.extend(
                    bound
                        .and_then(|it| st.ts.symbols_alone(it))
                        .into_iter()
                        .flatten(),
                );
            }
        }
        let symbols = st.m.holding(held);
        KCxt {
            cx: st.m.under(self.cx, s),
            plain: st.m.subst_scope(self.plain, symbols),
            names: self.names.clone(),
            first_of_the_cube: self.first_of_the_cube,
            of_the_cube: self.of_the_cube,
            theory,
        }
    }

    /// A cofibration's value, with no face put in, which keeps how it is written.
    pub fn cof(&self, st: &mut Reader<'_, '_>, face: TmId) -> Val {
        st.later(self.plain, face)
    }

    /// The context under each clause that can hold. None: the face holds.
    pub fn split(&self, st: &mut Reader<'_, '_>, face: Val) -> Option<Vec<(Clause, KCxt)>> {
        let face = self.face_here(st, face);
        let all = (face != Val::TOP).then(|| st.clauses(face))?;
        let under = |it: Clause| {
            let k = self.under(st, it.1);
            (it, k)
        };
        Some(all.into_iter().map(under).collect())
    }

    pub fn assumes_as(&self, other: &KCxt) -> bool {
        self.theory == other.theory && self.of_the_cube == other.of_the_cube
    }

    /// Whether the binder at level `shared - 1`, which both have, is one by its name and its type as it was bound.
    pub fn has_the_binder_of(&self, st: &Reader<'_, '_>, other: &KCxt, shared: u32) -> bool {
        let of = |k: &KCxt, l| match (k.names[l as usize], st.m.at_level(k.plain, l)) {
            (name, x) if st.var_lvl(x) == Some(Lvl(l)) => (name, x),
            (name, _) => (name, st.m.type_at(k.cx, l)),
        };
        shared
            .checked_sub(1)
            .is_none_or(|l| of(self, l) == of(other, l))
    }
}

/// A declared type at its arguments.
#[derive(Clone)]
pub struct App {
    pub whole: Val,
    pub levels: LevelArgs,
    pub args: Vec<Val>,
}

/// The fields of a record type, or of a constructor, from one on.
#[derive(Clone)]
pub struct Tele {
    ty: Val,
    which: u32,
    earlier: PVec<Val>,
}

impl Tele {
    /// Of a record type in head form.
    pub fn of(ty: Val) -> Tele {
        let (which, earlier) = (FIELDS, PVec::new());
        Tele { ty, which, earlier }
    }

    /// Of constructor `con` of a data type in head form.
    pub fn of_con(ty: Val, con: ConRef) -> Tele {
        let (which, earlier) = (con.con, PVec::new());
        Tele { ty, which, earlier }
    }

    pub fn labels(&self, st: &mut Reader<'_, '_>) -> Vec<Name> {
        let all = st.m.terms.labels(st.m.labels(self.ty));
        all.iter().map(|&it| st.name(it)).collect()
    }

    pub fn remaining(&self, st: &Reader<'_, '_>) -> usize {
        st.m.tele(self.ty, self.which).len() - self.earlier.len()
    }

    /// Of each, from the first, whether the type of a later one names it.
    pub fn named_later(&self, st: &mut Reader<'_, '_>) -> Vec<bool> {
        let all = st.m.tele(self.ty, self.which);
        st.m.named_later(all)
    }

    /// The type of the next.
    pub fn next_type(&self, st: &mut Reader<'_, '_>) -> Option<Val> {
        let (k, earlier) = (self.earlier.len(), &self.earlier);
        (self.remaining(st) > 0).then(|| st.m.entry_type(self.ty, self.which, k, |_, j| earlier[j]))
    }

    /// The next field of a record type.
    pub fn next(&self, st: &mut Reader<'_, '_>) -> Option<(Name, Val)> {
        let ty = self.next_type(st)?;
        let label = st.m.terms.labels(st.m.labels(self.ty))[self.earlier.len()];
        Some((st.name(label), ty))
    }

    /// The record of the values so far, which are all.
    pub fn record(&self, st: &mut Reader<'_, '_>) -> Val {
        let labels = st.m.labels(self.ty);
        st.m.record_value(labels, &Vec::from_iter(self.earlier.iter().copied()))
    }

    pub fn advance(&self, v: Val) -> Tele {
        let mut it = self.clone();
        it.earlier.push(v);
        it
    }
}

pub enum View {
    Type,
    /// `cod`: the Π itself, for [`Reader::inst`]
    Pi {
        name: Name,
        dom: Val,
        cod: Val,
    },
    Ext(Val),
    /// a record type of two fields or more whose labels are `0`, `1`, …: the surface's `×`
    RecTy(Tele),
    /// any other record type with no name
    Labeled(Tele),
    Data {
        sort: SortRef,
        app: App,
    },
    Record {
        id: RecordId,
        app: App,
    },
    /// the type, the face, the partial element
    SubTy([Val; 3]),
    IType,
    CofType,
    PrfType(Val),
    /// headed by a metavariable that is open
    Flex(MetaId, Val),
    Other(Val),
}

pub fn view(st: &mut Reader<'_, '_>, v: Val) -> View {
    let v = st.head_in_a_share(v);
    match st.m.view(v) {
        Form::Type(_) => View::Type,
        Form::Pi(..) => View::Pi {
            name: st.name(st.m.terms.binder(st.m.text_in(v))),
            dom: st.m.pi_dom(v),
            cod: v,
        },
        Form::Ext(..) => View::Ext(v),
        Form::RecTy(labels, _) => {
            let all = st.m.terms.labels(labels);
            let numbered = |(k, &it): (usize, _)| st.m.text_of(it) == k.to_string();
            match all.len() >= 2 && all.iter().enumerate().all(numbered) {
                true => View::RecTy(Tele::of(v)),
                false => View::Labeled(Tele::of(v)),
            }
        }
        Form::Data(..) | Form::Record(..) => {
            let (head, args) = st.constant(v);
            let (whole, args) = (v, args.to_vec());
            let app = |levels| App {
                whole,
                levels,
                args,
            };
            match st.ts.get(head) {
                Tm::DataTy(sort, ls) => View::Data { sort, app: app(ls) },
                Tm::RecordTy(id, ls) => View::Record { id, app: app(ls) },
                _ => unreachable!("a declared type"),
            }
        }
        Form::Sub(a, face, u) => View::SubTy([a, face, u]),
        Form::Interval => View::IType,
        Form::CofSort => View::CofType,
        Form::ProofSort(face) => View::PrfType(face),
        _ => match st.meta_at_the_head(v) {
            Some(m) => View::Flex(m, v),
            None => View::Other(v),
        },
    }
}

/// [`view`], but a definition at arguments is [`View::Other`] and is not unfolded.
pub fn view_unless_defined(st: &mut Reader<'_, '_>, v: Val) -> View {
    match st.through_solutions(v) {
        w if w.glued && w.v.waits() => View::Other(w.v),
        w => view(st, w.v),
    }
}

impl Reader<'_, '_> {
    pub(crate) fn inst(&mut self, pi: Val, x: Val) -> Val {
        self.m.pi_cod(pi, x)
    }

    pub(crate) fn step_by(&mut self, steps: u64) {
        self.m.meter.tick(A_STEP * steps);
    }

    /// What `work` gives, if it ends before the task has taken so many steps.
    pub(crate) fn broken_off_at<T>(
        &mut self,
        until: u64,
        work: impl FnOnce(&mut Self) -> T,
    ) -> Option<T> {
        self.within(until.saturating_sub(self.steps()), work)
    }

    /// What `work` gives within a quarter of the steps that are left: words say less before they run out.
    pub(crate) fn in_a_share<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        self.within(self.steps_left() / 4, work)
    }

    /// The head form, or the value as it stands if that is dear.
    pub(crate) fn head_in_a_share(&mut self, v: Val) -> Val {
        let at_sight = self.peek(v);
        match at_sight.neutral() {
            true => (self.in_a_share(|st| st.head_form(v))).unwrap_or(at_sight),
            false => at_sight,
        }
    }

    /// The same by a direct run, as the elaboration has computed it, within half of the steps that are left.
    pub(crate) fn head_by_a_direct_run(&mut self, v: Val) -> Val {
        let (at_sight, half) = (self.peek(v), self.m.meter.left() / 2);
        match at_sight.neutral() {
            true => (self.m.force_directly(at_sight, half)).unwrap_or(at_sight),
            false => at_sight,
        }
    }

    pub(crate) fn steps_left(&self) -> u64 {
        self.m.meter.left() / A_STEP
    }

    pub(crate) fn probe_stack(&self) {
        self.m.meter.probe();
    }

    /// As it stands, through what has been computed.
    pub(crate) fn peek(&self, v: Val) -> Val {
        self.as_computed(v, drop)
    }

    /// The level of the variable that it is.
    pub(crate) fn var_lvl(&self, v: Val) -> Option<Lvl> {
        match self.m.view(self.peek(v)) {
            Form::Var(l) if l < METAS => Some(Lvl(l)),
            _ => None,
        }
    }

    /// The variable at the head of a stuck value, as it stands.
    pub(crate) fn head_variable(&self, v: Val) -> Option<Lvl> {
        let mut v = self.peek(v);
        while v.stuck() && self.m.is_frame(v) {
            v = self.m.part(v, 0);
        }
        self.var_lvl(v)
    }

    /// The type of a field of `record : ty`.
    pub(crate) fn field_type(&mut self, ty: Val, record: Val, label: Name) -> Option<Val> {
        let (ty, label) = (
            self.head_in_a_share(ty),
            self.m.name(&self.ts.name_str(label)),
        );
        self.m.field_by_name(ty, record, label)
    }

    pub(crate) fn dims(&mut self, ext: Val, dims: &[Val]) -> Val {
        let dims = self.m.run_of(dims);
        self.m.family(ext, dims)
    }

    /// 𝕀, 𝔽 or a sort of proofs, as it stands.
    pub(crate) fn is_a_binder_sort(&self, ty: Val) -> bool {
        matches!(
            self.m.view(self.peek(ty)),
            Form::Interval | Form::CofSort | Form::ProofSort(_)
        )
    }

    /// The text of a closure.
    pub(crate) fn text(&self, closure: Val) -> new::Node<'_> {
        self.m.node(self.m.text_in(closure))
    }

    /// `a ∧ b`.
    pub(crate) fn both(&mut self, a: Val, b: Val) -> Val {
        self.m.connected(1, a, b)
    }

    pub(crate) fn all_of(&mut self, atoms: &[Val]) -> Val {
        atoms.iter().fold(Val::TOP, |all, &it| self.both(all, it))
    }

    /// Whether a Π is dependent.
    pub(crate) fn names_its_variable(&self, pi: Val) -> bool {
        matches!(self.text(pi), new::Node::Pi(_, cod) if self.m.terms.mentions(cod, 0, 1))
    }

    /// The names of an extension type's dimensions.
    pub(crate) fn ext_names(&mut self, ext: Val) -> Vec<Name> {
        let names = self.m.terms.dimensions(self.m.text_in(ext));
        let n = self.m.binds(ext);
        let name = |k| self.name(names.get(k).copied().unwrap_or_default());
        (0..n).map(name).collect()
    }

    /// An extension type of one dimension with a face at each end, in order.
    pub(crate) fn is_a_type_of_paths(&self, ext: Val) -> bool {
        let end = |face| match self.m.node(face) {
            new::Node::Eq(i, end) if self.m.terms.var(i) == Some(0) => Some(self.m.terms.tag(end)),
            _ => None,
        };
        matches!(self.text(ext), new::Node::Ext(1, _, [[a, _], [b, _]])
            if (end(*a), end(*b)) == (Some(new::tag::I0), Some(new::tag::I1)))
    }

    pub(crate) fn record_tele(&mut self, ty: Val) -> Option<Tele> {
        let ty = self.head_in_a_share(ty);
        matches!(self.m.kind_of(ty), Some(Kind::RecTy | Kind::Record)).then(|| Tele::of(ty))
    }

    pub(crate) fn proj(&mut self, v: Val, label: Name) -> Val {
        let label = self.m.name(&self.ts.name_str(label));
        self.m.proj(v, label)
    }
}

/// What `work` gives, or the limit that it met. The task may go on.
pub(crate) fn caught<'a, 'h, T>(
    st: &mut Reader<'a, 'h>,
    work: impl FnOnce(&mut Reader<'a, 'h>) -> T,
) -> Result<T, antt_terms::store::ResourceLimitExceeded> {
    let limits = st.g.limits();
    st.catch(limits, work)
        .map_err(|resource| antt_terms::store::ResourceLimitExceeded {
            resource,
            bytes: 0,
            limit: limits.max_steps,
            steps: st.steps(),
        })
}
