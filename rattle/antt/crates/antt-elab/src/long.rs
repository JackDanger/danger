// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A term is a graph and a text is a tree. Where the tree is too long to print, the large parts that stand at several places are bound by `let`s, at the types that
//! the kernel's rules give them.

use crate::elab::shows::kcx::{Form, KCxt, Reader, Tele, Val, View, view};
use antt_terms::data::Face;
use antt_terms::globals::ItemRef;
use antt_terms::store::Limits;
use antt_terms::syntax::{
    ConRef, DefId, Fields, Ix, LevelArgs, Name, RecordId, SortRef, Terms, Tm, TmId,
};
use antt_terms::{Globals, StackBudget};
use antt_text::hashed::{Map, Set};
use antt_text::session::{LONG, Shortened};
use std::collections::BTreeMap;

/// The fewest nodes of a part that gets a name.
const LARGE: u64 = 32;
/// The most nodes of a term that is typed whole.
const MOST_CHECKED: u64 = 1 << 18;
/// How many long terms of one item are gone into.
const MOST: u32 = 4096;
/// The steps that one item may take: a step for each node that is visited, and those of typing.
const STEPS: u64 = 1 << 24;

/// For [`antt_text::session::print_items_with_lets`]: the short form of each term that the print of `item` writes, and how many nodes they have then.
/// `None`: a limit was met.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "a print of what the kernel holds, of which nothing is kept"
)]
pub fn shortened(g: &Globals, item: ItemRef, stack: StackBudget) -> Option<(Shortened, u64)> {
    crate::values::has_a_kernel(g).ok()?;
    let ts = g.terms();
    let limits = Limits {
        stack,
        max_steps: g.limits().max_steps.min(STEPS),
        ..g.limits()
    };
    let work = |st: &mut Reader<'_, '_>| {
        (st.m.keeps_folded, st.m.lazily, st.meets_no_meta) = (true, true, true);
        let (cx, left) = (KCxt::empty(), MOST);
        let (con, face, around, sizes, names, all, nodes) = Default::default();
        let (face_around, nothing_repeats_at) = (Val::TOP, None);
        let mut on = Long {
            ts,
            item,
            con,
            face,
            around,
            face_around,
            nothing_repeats_at,
            left,
            sizes,
            names,
            all,
            nodes,
        };
        match item {
            ItemRef::Def(d) => {
                let def = g.def(d)?;
                let ty = on.root(&cx, st, def.ty, None);
                let ty = cx.lazy(st, ty);
                def.body.held().map(|it| on.root(&cx, st, it, Some(ty)));
            }
            ItemRef::Record(r) => {
                let decl = g.record(r)?;
                let cx = on.parameters(&cx, st, decl.formation_ty, decl.nparams());
                on.fields(&cx, st, decl.fields);
            }
            ItemRef::Data(d) => {
                let decl = g.data(d)?;
                let inner = on.parameters(&cx, st, decl.sorts[0].formation_ty, decl.nparams());
                (decl.sorts.iter()).for_each(|it| _ = on.root(&cx, st, it.formation_ty, None));
                for (k, con) in (1..).zip(&decl.cons) {
                    let Some(path) = &con.path else {
                        on.root(&cx, st, con.ctor_ty, None);
                        continue;
                    };
                    on.con = k;
                    let inner = on.fields(&inner, st, con.fields);
                    on.root(&inner, st, path.sort_tm, None);
                    let inner =
                        (path.dims.iter()).fold(inner, |cx, &i| cx.bind(st, i, Val::INTERVAL));
                    let dimension = |i| ts.add(Tm::Var(Ix(con.dims - 1 - i)));
                    for (&(face, it), nth) in path.boundary.iter().zip(0..) {
                        let [r, s] = match face {
                            Face::End { dim, end: true } => [dimension(dim), ts.add(Tm::I1)],
                            Face::End { dim, .. } => [dimension(dim), ts.add(Tm::I0)],
                            Face::Diag { lo, hi } => [lo, hi].map(dimension),
                        };
                        let there = under(&inner, st, ts.add(Tm::CofEq(r, s)))?;
                        on.face = nth;
                        on.root(&there, st, it, None);
                    }
                    (on.con, on.face) = (0, 0);
                }
            }
        }
        Some((on.all, on.nodes))
    };
    // (a panic here is dropped: the item prints without lets)
    let found = || crate::values::over_the_items(g, limits, work);
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(found))
        .ok()?
        .ok()?
}

/// The context under `face`, if that has one clause.
fn under(cx: &KCxt, st: &mut Reader<'_, '_>, face: TmId) -> Option<KCxt> {
    let face = cx.cof(st, face);
    under_the_value(cx, st, face)
}

fn under_the_value(cx: &KCxt, st: &mut Reader<'_, '_>, face: Val) -> Option<KCxt> {
    match cx.split(st, face) {
        Some(all) => (all.into_iter().map(|it| Some(it.1))).reduce(|_, _| None)?,
        None => Some(cx.clone()),
    }
}

/// The types of the parts of a record or of a constructor's application at `ty`.
fn fields_of(st: &mut Reader<'_, '_>, node: Tm, ty: Val) -> Option<Tele> {
    let Tm::Con(c, _) = node else {
        return st.record_tele(ty);
    };
    let ty = st.head_in_a_share(ty);
    matches!(st.m.view(ty), Form::Data(d, ..) if st.m.outer_id(d.0).1 == c.data.0)
        .then(|| Tele::of_con(ty, c))
}

/// The domain of a function type, and the type itself.
fn pi_of(st: &mut Reader<'_, '_>, ty: Option<Val>) -> Option<(Val, Val)> {
    match view(st, ty?) {
        View::Pi { dom, cod, .. } => Some((dom, cod)),
        _ => None,
    }
}

/// The codomain at `x`, which is evaluated only if it is named there.
fn codomain(cx: &KCxt, st: &mut Reader<'_, '_>, pi: Val, x: TmId) -> Val {
    let x = if_named(cx, st, st.names_its_variable(pi), x);
    st.inst(pi, x)
}

fn if_named(cx: &KCxt, st: &mut Reader<'_, '_>, named: bool, x: TmId) -> Val {
    if named { cx.lazy(st, x) } else { Val::STAR }
}

/// A node is visited, for a whole step.
fn visits(st: &mut Reader<'_, '_>) {
    st.m.meter.tick_steps(1);
}

/// Some of its parts may stand under a face.
fn has_a_face(ts: &Terms, t: TmId) -> bool {
    match ts.get(t) {
        Tm::Pi(_, a, _) => matches!(ts.get(a), Tm::PrfType(_)),
        Tm::Let(..) | Tm::The(..) | Tm::Lam(..) | Tm::App(..) | Tm::Con(..) => false,
        Tm::RecTy(_) | Tm::Rec(_) | Tm::Proj(..) | Tm::Coe(..) | Tm::Bind(..) => false,
        _ => true,
    }
}

/// It has a type only where one is given.
fn is_checked(ts: &Terms, t: TmId) -> bool {
    matches!(
        ts.get(t),
        Tm::Con(..) | Tm::Rec(_) | Tm::Lam(..) | Tm::ExtLam(..)
    )
}

/// Its place has no say in its type.
fn has_one_type(ts: &Terms, mut t: TmId) -> bool {
    while let Tm::Let(.., body) = ts.get(t) {
        t = body;
    }
    let binds = matches!(ts.get(t), Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..));
    let put_in = matches!(
        ts.get(t),
        Tm::InS(_) | Tm::Sys(_) | Tm::VIn(..) | Tm::Box(..)
    );
    !(binds || put_in || is_checked(ts, t))
}

struct Long<'t> {
    ts: &'t Terms,
    /// a declaration's forms are read off its text
    item: ItemRef,
    /// the path constructor in hand
    con: u32,
    /// and its face
    face: u32,
    /// the values of the `let`s around the term in hand that have one type, by their levels
    around: BTreeMap<u32, TmId>,
    /// a face that holds at the system in hand, and that its context does not assume
    face_around: Val,
    /// the depth of an enclosing term in which no movable part is repeated: a subterm at that depth needs no lets
    nothing_repeats_at: Option<u32>,
    /// how many more long terms are gone into
    left: u32,
    sizes: Map<TmId, u64>,
    /// how many have been given
    names: u32,
    all: Shortened,
    nodes: u64,
}

/// A node, the binders over it below the root, and the variables around the root.
type At = (TmId, u32, u32);

/// What is known of the parts below one root.
#[derive(Default)]
struct Parts {
    /// the variables around the root, without the new `let`s
    base: u32,
    /// trees that are equal have one number
    numbers: Map<(std::mem::Discriminant<Tm>, String, Vec<u32>), u32>,
    /// the number, and the outermost binder below the root that the node names
    known: Map<At, (u32, u32)>,
    places: Map<u32, u32>,
    repeats: bool,
    seen: Set<At>,
    /// the numbers that have been gone into
    entered: Set<u32>,
    by_places: bool,
    /// how many faces the node in hand stands under: it may have no type where they do not hold
    faces: u32,
    lets: Vec<u32>,
    /// the level of the `let` that has it
    let_of: Map<u32, u32>,
}

/// Each with its name, type and value.
type Lets = Vec<(Name, [TmId; 2])>;

/// A term under new `let`s.
struct Bound {
    cx: KCxt,
    lets: Lets,
    body: TmId,
    /// one of them has its type from a place at which it stands
    by_a_place: bool,
    /// some part that could move stands twice
    repeats: bool,
}

impl Long<'_> {
    fn size(&mut self, st: &mut Reader<'_, '_>, t: TmId) -> u64 {
        if let Some(&known) = self.sizes.get(&t) {
            return known;
        }
        st.probe_stack();
        let parts = self.ts.children_under(t).into_iter();
        let size = parts.fold(1u64, |n, it| n.saturating_add(self.size(st, it.0)));
        self.sizes.insert(t, size);
        size
    }

    fn root(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
        let short = self.term(cx, st, t, ty);
        self.nodes = self.nodes.saturating_add(self.size(st, short));
        (self.all).insert((t, cx.lvl().0 + self.face, self.con), short);
        short
    }

    /// The context under the first `n` binders of `ty`.
    fn parameters(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, ty: TmId, n: usize) -> KCxt {
        let (mut cx, mut rest) = (cx.clone(), self.root(cx, st, ty, None));
        for _ in 0..n {
            let Tm::Pi(x, a, b) = self.ts.get(rest) else {
                unreachable!("a binder for each parameter")
            };
            let dom = cx.lazy(st, a);
            (cx, rest) = (cx.bind(st, x, dom), b);
        }
        cx
    }

    fn fields(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, all: Fields) -> KCxt {
        (0..all.len()).fold(cx.clone(), |cx, k| {
            let (x, ty) = self.ts.field(all, k);
            let ty = self.root(&cx, st, ty, None);
            let ty = cx.lazy(st, ty);
            cx.bind(st, x, ty)
        })
    }

    /// No `let` may stand around it.
    fn keeps_its_form(&self, t: TmId) -> bool {
        let mut head = t;
        while let Tm::App(f, _) = self.ts.get(head) {
            head = f;
        }
        match self.ts.get(head) {
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) => true,
            Tm::SubTy(..) | Tm::Sys(_) | Tm::Ext(..) | Tm::ExtBody(..) => true,
            Tm::Def(..) | Tm::Elim(..) | Tm::RecordTy(..) | Tm::RecTy(_) | Tm::Let(..) => false,
            Tm::DataTy(SortRef { data, .. }, _) | Tm::Con(ConRef { data, .. }, _) => {
                self.item == ItemRef::Data(data)
            }
            _ => !matches!(self.item, ItemRef::Def(_)),
        }
    }

    /// `ty`: the type of `t`, if that is known.
    fn term(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
        if self.size(st, t) <= LONG || self.left == 0 {
            return t;
        }
        self.left -= 1;
        // (what cannot be gone into gets its `let`s around it)
        let shut = matches!(self.ts.get(t), Tm::LamP(face, _) if under(cx, st, face).is_none());
        if !shut && self.keeps_its_form(t) || self.nothing_repeats_at == Some(cx.lvl().0) {
            return self.below(cx, st, t, ty);
        }
        let ts = self.ts;
        let around = |lets: &Lets, body| {
            let one =
                |body, &(x, [ty, value]): &(_, [TmId; 2])| ts.add(Tm::Let(x, ty, value, body));
            lets.iter().rev().fold(body, one)
        };
        let (mut bound, names) = (self.with_parts_bound(cx, st, (t, ty), true), self.names);
        // (what has its type from one place may stand at another type elsewhere)
        if bound.by_a_place {
            let whole = around(&bound.lets, bound.body);
            let holds = self.size(st, whole) <= MOST_CHECKED
                && match ty {
                    Some(ty) => cx.check(st, whole, ty).is_ok(),
                    None => cx.check_sort(st, whole).is_ok() || cx.infer(st, whole).is_ok(),
                };
            if !holds {
                self.names = names - bound.lets.len() as u32;
                bound = self.with_parts_bound(cx, st, (t, ty), false);
            }
        }
        let levels = cx.lvl().0..;
        let values = levels.zip(bound.lets.iter().map(|it| it.1[1]));
        (self.around).extend(values.filter(|it| !is_checked(ts, it.1)));
        let here = (!bound.repeats).then_some(cx.lvl().0);
        let outer = std::mem::replace(&mut self.nothing_repeats_at, here);
        let body = self.below(&bound.cx, st, bound.body, ty);
        self.nothing_repeats_at = outer;
        self.around.split_off(&cx.lvl().0);
        around(&bound.lets, body)
    }

    /// `t` with its parts shortened, as far as their contexts are known: a part under a face is gone into only where the face holds.
    /// What is evaluated has been shortened, since a term is evaluated as a tree.
    fn below(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
        if self.size(st, t) <= LONG {
            return t;
        }
        st.probe_stack();
        let ts = self.ts;
        let mut parts = Vec::from_iter(ts.children_under(t).into_iter().map(|it| it.0));
        // (under a proof of the face; where that has several clauses, only the rows of a system are read, each where both hold)
        let proved = |st: &mut Reader<'_, '_>, face, body| {
            let there = under(cx, st, face);
            let left = there.is_none().then(|| cx.cof(st, face));
            let inner = there.or_else(|| matches!(ts.get(body), Tm::Sys(_)).then(|| cx.clone()))?;
            let proofs = inner.eval(st, ts.add(Tm::PrfType(face)));
            Some((inner.define(st, ts.name("_"), proofs, Val::STAR), left))
        };
        match ts.get(t) {
            Tm::Pi(x, a, b) => {
                parts[0] = self.term(cx, st, a, None);
                let inner = match ts.get(a) {
                    Tm::PrfType(face) => proved(st, face, b),
                    _ => {
                        let dom = cx.lazy(st, parts[0]);
                        Some((cx.bind(st, x, dom), None))
                    }
                };
                parts[1] = match inner {
                    Some((inner, None)) => self.term(&inner, st, b, None),
                    Some((inner, Some(face))) => self.system(&inner, st, (b, face), None),
                    None => b,
                };
            }
            Tm::Lam(_, body) | Tm::ILam(_, body) | Tm::CLam(_, body) | Tm::LamP(_, body) => {
                let pi = pi_of(st, ty);
                let (inner, left) = match (ts.get(t), pi) {
                    (Tm::ILam(x, _), _) => (cx.bind(st, x, Val::INTERVAL), None),
                    (Tm::CLam(x, _), _) => (cx.bind(st, x, Val::COF_SORT), None),
                    (Tm::Lam(x, _), Some(pi)) => (cx.bind(st, x, pi.0), None),
                    (Tm::LamP(face, _), _) if let Some(it) = proved(st, face, body) => it,
                    _ => return t,
                };
                let x = inner.value(st, 0);
                let cod = |cx: &KCxt, st: &mut Reader<'_, '_>| {
                    let pi = cx.theory().put_all(st, pi?.1);
                    Some(st.inst(pi, x))
                };
                *parts.last_mut().expect("a body") = match left {
                    None => {
                        let cod = cod(&inner, st);
                        self.term(&inner, st, body, cod)
                    }
                    Some(face) => {
                        self.face_around = face;
                        self.rows(&inner, st, body, &cod)
                    }
                };
            }
            Tm::Sys(_) => {
                return self.rows(cx, st, t, &|cx, st| Some(cx.theory().put_all(st, ty?)));
            }
            Tm::App(..) => {
                let (mut head, mut arguments) = (t, Vec::new());
                while let Tm::App(f, x) = ts.get(head) {
                    arguments.push(x);
                    head = f;
                }
                head = self.term(cx, st, head, None);
                let small = self.size(st, head) <= LONG;
                let mut ty = small.then(|| cx.infer(st, head).ok()).flatten();
                for x in arguments.into_iter().rev() {
                    let pi = pi_of(st, ty);
                    let x = self.term(cx, st, x, pi.map(|it| it.0));
                    head = ts.add(Tm::App(head, x));
                    ty = pi.map(|pi| codomain(cx, st, pi.1, x));
                }
                return head;
            }
            Tm::The(a, it) => {
                parts[0] = self.term(cx, st, a, None);
                let of = cx.lazy(st, parts[0]);
                parts[1] = self.term(cx, st, it, Some(of));
            }
            Tm::Let(x, a, value, body) => {
                parts[0] = self.term(cx, st, a, None);
                let of = cx.lazy(st, parts[0]);
                parts[1] = self.term(cx, st, value, Some(of));
                let it = cx.lazy(st, parts[1]);
                let inner = cx.define(st, x, of, it);
                if self.size(st, value) >= LARGE && has_one_type(ts, value) {
                    self.around.insert(cx.lvl().0, parts[1]);
                }
                parts[2] = self.term(&inner, st, body, ty);
                self.around.remove(&cx.lvl().0);
            }
            Tm::RecTy(fields) => {
                let mut inner = cx.clone();
                for (k, part) in parts.iter_mut().enumerate() {
                    *part = self.term(&inner, st, *part, None);
                    let ty = inner.lazy(st, *part);
                    inner = inner.bind(st, ts.field(fields, k).0, ty);
                }
            }
            Tm::SubTy(a, _, rows) | Tm::ExtBody(a, rows) => {
                parts[0] = self.term(cx, st, a, None);
                let there = match (ts.get(t), ts.get(rows)) {
                    (Tm::SubTy(_, face, _), Tm::Sys(_)) => Some((cx.clone(), cx.cof(st, face))),
                    (_, Tm::Sys(_)) => Some((cx.clone(), Val::TOP)),
                    (Tm::SubTy(_, face, _), _) => under(cx, st, face).map(|it| (it, Val::TOP)),
                    _ => None,
                };
                if let Some((there, face)) = there {
                    let of = Some(there.lazy(st, parts[0]));
                    *parts.last_mut().expect("rows") = self.system(&there, st, (rows, face), of);
                }
            }
            Tm::InS(it) => {
                let of = match ty.map(|ty| view(st, ty)) {
                    Some(View::SubTy([of, ..])) => Some(of),
                    _ => None,
                };
                parts[0] = self.term(cx, st, it, of);
            }
            Tm::ExtLam(x, body) => {
                let inner = cx.bind(st, x, Val::INTERVAL);
                let of = match ty.map(|ty| view(st, ty)) {
                    Some(View::Ext(it)) => Some(it).filter(|it| st.m.binds(*it) == 1),
                    _ => None,
                };
                let of = of.map(|it| st.dims(it, &[inner.value(st, 0)]));
                parts[0] = self.term(&inner, st, body, of);
            }
            Tm::Coe(..) => {
                let line = cx.bind(st, ts.name("i"), Val::INTERVAL);
                parts[2] = self.term(&line, st, parts[2], None);
                let from = cx.eval(st, parts[0]);
                let there = st.m.push_on(cx.env(), from);
                let short = self.size(st, parts[2]) <= MOST_CHECKED;
                let of = short.then(|| st.eval(there, parts[2]));
                parts[3] = self.term(cx, st, parts[3], of);
            }
            node @ (Tm::Rec(_) | Tm::Con(..)) => {
                let mut fields = ty.and_then(|ty| fields_of(st, node, ty));
                let named = (fields.as_ref()).map_or(Vec::new(), |it| it.named_later(st));
                for (k, part) in parts.iter_mut().enumerate() {
                    let its = fields.as_ref().and_then(|it| it.next_type(st));
                    *part = self.term(cx, st, *part, its);
                    let short = its.filter(|_| self.size(st, *part) <= MOST_CHECKED);
                    let x = short.map(|_| if_named(cx, st, named[k], *part));
                    fields = fields.zip(x).map(|(all, x)| all.advance(x));
                }
            }
            // (what these bind is a dimension)
            Tm::Proj(..) | Tm::OutS(_) | Tm::Ext(..) | Tm::ExtApp(_) => {
                let line = cx.bind(st, ts.name("i"), Val::INTERVAL);
                for (part, (_, more)) in parts.iter_mut().zip(ts.children_under(t)) {
                    *part = self.term(if more == 0 { cx } else { &line }, st, *part, None);
                }
            }
            _ => return t,
        }
        ts.rebuild(t, &parts)
    }

    /// [`Self::term`]; if it is a system, it stands under `face`.
    fn system(
        &mut self,
        cx: &KCxt,
        st: &mut Reader<'_, '_>,
        (t, face): (TmId, Val),
        ty: Option<Val>,
    ) -> TmId {
        self.face_around = face;
        let short = self.term(cx, st, t, ty);
        self.face_around = Val::TOP;
        short
    }

    /// A system, each row under its face and the one around, if that has one clause. `ty`: the type there.
    fn rows(
        &mut self,
        cx: &KCxt,
        st: &mut Reader<'_, '_>,
        t: TmId,
        ty: &dyn Fn(&KCxt, &mut Reader<'_, '_>) -> Option<Val>,
    ) -> TmId {
        let mut parts = self.ts.children(t);
        let around = std::mem::replace(&mut self.face_around, Val::TOP);
        for row in parts.chunks_mut(2) {
            let [around, own] = [around, cx.cof(st, row[0])].map(|it| st.m.force(it));
            let face = st.m.cof_and(around, own);
            if let (Some(there), [_, it]) = (under_the_value(cx, st, face), row) {
                let long = self.size(st, *it) > LONG;
                let ty = long.then(|| ty(&there, st)).flatten();
                *it = self.term(&there, st, *it, ty);
            }
        }
        self.ts.rebuild(t, &parts)
    }

    /// `by_places`: also what can only be checked gets a name, at the type of its first place.
    fn with_parts_bound(
        &mut self,
        cx: &KCxt,
        st: &mut Reader<'_, '_>,
        (t, ty): (TmId, Option<Val>),
        by_places: bool,
    ) -> Bound {
        let base = cx.lvl().0;
        let p = &mut Parts {
            base,
            by_places,
            ..Parts::default()
        };
        let mut to = Bound {
            cx: cx.clone(),
            lets: Vec::new(),
            body: t,
            by_a_place: false,
            repeats: true,
        };
        for (level, value) in self.around.clone() {
            let number = self.number(st, p, (value, 0, level)).0;
            p.let_of.entry(number).or_insert(level);
        }
        self.count(st, p, (t, 0, base));
        p.seen.clear();
        to.repeats = p.repeats;
        if p.repeats {
            self.bind(st, p, &mut to, (t, 0, base), ty);
        }
        to.body = self.named(st, p, (t, 0, base), (0, false), &mut Map::default());
        to
    }

    /// A node that names no binder below the root, if it is short under the `let`s so far.
    fn short(&mut self, st: &mut Reader<'_, '_>, p: &mut Parts, at: At) -> Option<TmId> {
        let short = self.named(st, p, at, (at.1, false), &mut Map::default());
        (self.size(st, short) <= LONG).then_some(short)
    }

    /// The same, if it may be taken for an element of `ty`.
    fn short_at(
        &mut self,
        st: &mut Reader<'_, '_>,
        p: &mut Parts,
        cx: &KCxt,
        at: At,
        ty: Val,
    ) -> Option<TmId> {
        let short = self.short(st, p, at)?;
        (p.faces == 0 || cx.check(st, short, ty).is_ok()).then_some(short)
    }

    /// The `let`s for the parts of a node, and then for the node. `ty`: the type at its place, if that is known.
    fn bind(
        &mut self,
        st: &mut Reader<'_, '_>,
        p: &mut Parts,
        to: &mut Bound,
        at: At,
        ty: Option<Val>,
    ) {
        let (ts, (t, under, around)) = (self.ts, at);
        if self.size(st, t) < LARGE {
            return;
        }
        visits(st);
        st.probe_stack();
        let (number, names) = self.number(st, p, at);
        let moves = names >= under;
        if moves && p.let_of.contains_key(&number) {
            return;
        }
        if !(if moves {
            p.entered.insert(number)
        } else {
            p.seen.insert(at)
        }) {
            return;
        }
        let typed = moves && p.by_places;
        let here = |part| (part, under, around);
        match ts.get(t) {
            Tm::App(..) if typed => {
                let (mut head, mut arguments) = (t, Vec::new());
                while let Tm::App(f, x) = ts.get(head) {
                    arguments.push(x);
                    head = f;
                }
                self.bind(st, p, to, here(head), None);
                let head = self.short(st, p, here(head));
                let mut ty = head.and_then(|it| to.cx.infer(st, it).ok());
                while let Some(x) = arguments.pop() {
                    let pi = pi_of(st, ty);
                    self.bind(st, p, to, here(x), pi.map(|it| it.0));
                    let pi = pi.filter(|_| !arguments.is_empty());
                    let x = pi.and_then(|pi| self.short_at(st, p, &to.cx, here(x), pi.0));
                    ty = pi.zip(x).map(|(pi, x)| codomain(&to.cx, st, pi.1, x));
                }
            }
            node @ (Tm::Con(..) | Tm::Rec(_)) if typed => {
                let mut fields = ty.and_then(|ty| fields_of(st, node, ty));
                let named = (fields.as_ref()).map_or(Vec::new(), |it| it.named_later(st));
                for (k, (x, _)) in ts.children_under(t).into_iter().enumerate() {
                    let its = fields.as_ref().and_then(|it| it.next_type(st));
                    self.bind(st, p, to, here(x), its);
                    let its = its.filter(|_| k + 1 < named.len());
                    let x = its.and_then(|its| self.short_at(st, p, &to.cx, here(x), its));
                    let x = x.map(|x| if_named(&to.cx, st, named[k], x));
                    fields = fields.zip(x).map(|(all, x)| all.advance(x));
                }
            }
            Tm::The(a, it) if typed => {
                self.bind(st, p, to, here(a), None);
                let of = self.short(st, p, here(a));
                let of = of.filter(|&a| p.faces == 0 || to.cx.check_sort(st, a).is_ok());
                let of = of.map(|a| to.cx.lazy(st, a));
                self.bind(st, p, to, here(it), of);
            }
            _ => {
                let face = u32::from(has_a_face(ts, t));
                p.faces += face;
                for (part, more) in ts.children_under(t) {
                    self.bind(st, p, to, (part, under + more, around), None);
                }
                p.faces -= face;
            }
        }
        let checked = is_checked(ts, t);
        let no_term = matches!(ts.get(t), Tm::Sys(_) | Tm::Spec(_) | Tm::ExtBody(..));
        // (it has no count if it stood first with a variable for a value that it writes out here)
        let once = p.places.get(&number).is_none_or(|it| *it < 2);
        if !moves || no_term || once || checked && (!typed || ty.is_none()) {
            return;
        }
        let found = match ty.filter(|_| checked) {
            Some(ty) => (self.short_at(st, p, &to.cx, at, ty)).map(|it| (it, ty)),
            None => (self.short(st, p, at)).and_then(|it| Some((it, to.cx.infer(st, it).ok()?))),
        };
        let Some((value, ty)) = found else {
            return;
        };
        let ty = to.cx.quote(st, ty);
        let of = (ty, 0, to.cx.lvl().0);
        let ty = self.named(st, p, of, (0, false), &mut Map::default());
        if self.size(st, ty) < self.size(st, t) {
            self.names += 1;
            let (x, of) = (ts.name(&format!("t{}", self.names)), to.cx.lazy(st, ty));
            let it = to.cx.lazy(st, value);
            to.cx = to.cx.define(st, x, of, it);
            to.lets.push((x, [ty, value]));
            to.by_a_place |= checked;
            p.let_of.insert(number, p.base + p.lets.len() as u32);
            p.lets.push(number);
        }
    }

    fn number(
        &mut self,
        st: &mut Reader<'_, '_>,
        p: &mut Parts,
        at @ (t, under, around): At,
    ) -> (u32, u32) {
        if let Some(&known) = p.known.get(&at) {
            return known;
        }
        visits(st);
        st.probe_stack();
        let (ts, mut names, mut parts) = (self.ts, u32::MAX, Vec::new());
        let levels = |ls: LevelArgs| {
            String::from_iter((0..ls.len()).map(|k| format!("{:?}", ts.level_arg(ls, k))))
        };
        // (what it holds beside its parts: numbers in front of theirs, and the rest as a text)
        let mut own = String::new();
        match ts.get(t) {
            Tm::Var(Ix(i)) if i < under => {
                names = under - 1 - i;
                parts.extend([0, i]);
            }
            Tm::Var(Ix(i)) => {
                let level = around - 1 - (i - under);
                match (level.checked_sub(p.base), self.around.get(&level)) {
                    (Some(k), _) => return (p.lets[k as usize], u32::MAX),
                    (_, Some(&value)) => return self.number(st, p, (value, 0, level)),
                    _ => parts.extend([1, level]),
                }
            }
            Tm::Def(DefId(it), ls) | Tm::RecordTy(RecordId(it), ls) => {
                parts.push(it);
                own = levels(ls);
            }
            Tm::DataTy(SortRef { data, sort: k }, ls)
            | Tm::Elim(SortRef { data, sort: k }, ls)
            | Tm::PathCon(ConRef { data, con: k }, ls) => {
                parts.extend([data.0, k]);
                own = levels(ls);
            }
            Tm::Con(c, _) => parts.extend([c.data.0, c.con]),
            Tm::Type(l) => own = format!("{:?}", ts.get_level(l)),
            Tm::Proj(_, f) => own = ts.name_str(f).to_string(),
            Tm::RecTy(fs) | Tm::Rec(fs) => {
                let labels = (0..fs.len()).map(|k| ts.name_str(ts.field(fs, k).0));
                own = format!("{:?}", Vec::from_iter(labels));
            }
            Tm::Lit(l) => own = ts.with_lit(l, |it| format!("{:?}{:?}", it.ext, it.bytes)),
            it @ (Tm::CofSym(_) | Tm::Meta(_)) => own = format!("{it:?}"),
            _ => {}
        }
        for (part, more) in ts.children_under(t) {
            let (number, its) = self.number(st, p, (part, under + more, around));
            names = names.min(its);
            parts.extend([number, more]);
        }
        let next = p.numbers.len() as u32;
        let key = (std::mem::discriminant(&ts.get(t)), own, parts);
        let known = (*p.numbers.entry(key).or_insert(next), names);
        p.known.insert(at, known);
        known
    }

    fn count(&mut self, st: &mut Reader<'_, '_>, p: &mut Parts, at @ (t, under, around): At) {
        if self.size(st, t) < LARGE {
            return;
        }
        visits(st);
        st.probe_stack();
        let (number, names) = self.number(st, p, at);
        let may_move = names >= under;
        let first = match may_move {
            true => {
                let places = p.places.entry(number).or_default();
                *places += 1;
                p.repeats |= *places > 1;
                *places == 1
            }
            false => p.seen.insert(at),
        };
        if first {
            for (part, more) in self.ts.children_under(t) {
                self.count(st, p, (part, under + more, around));
            }
        }
    }

    /// The node under the `let`s so far, without the first `dropped` binders below the root, which it does not name.
    /// `as_it_is`: its form is read, so no name may stand for it.
    fn named(
        &mut self,
        st: &mut Reader<'_, '_>,
        p: &mut Parts,
        at @ (t, under, around): At,
        (dropped, as_it_is): (u32, bool),
        done: &mut Map<(At, bool), TmId>,
    ) -> TmId {
        if let Some(&known) = done.get(&(at, as_it_is)) {
            return known;
        }
        visits(st);
        st.probe_stack();
        let (ts, (number, names)) = (self.ts, self.number(st, p, at));
        let depth = p.base + p.lets.len() as u32 + under - dropped;
        let variable = |level: u32| ts.add(Tm::Var(Ix(depth - 1 - level)));
        let its = p
            .let_of
            .get(&number)
            .filter(|_| names >= under && !as_it_is);
        let new = match (ts.get(t), its) {
            (_, Some(&level)) => variable(level),
            (Tm::Var(Ix(i)), _) if i >= under => variable(around - 1 - (i - under)),
            (node, _) => {
                let old = ts.children_under(t);
                let mut parts = Vec::new();
                for (k, &(part, more)) in old.iter().enumerate() {
                    let read = match node {
                        Tm::Spec(_) => true,
                        Tm::App(..) => as_it_is && k == 0,
                        _ => false,
                    };
                    let at = (part, under + more, around);
                    parts.push(self.named(st, p, at, (dropped, read), done));
                }
                match old.iter().map(|it| it.0).eq(parts.iter().copied()) {
                    true => t,
                    false => ts.rebuild(t, &parts),
                }
            }
        };
        done.insert((at, as_it_is), new);
        new
    }
}
