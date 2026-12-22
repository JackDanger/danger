// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The witness (matches §17): of a value that does not hang on some variables, one that converts with it and does not name them.

use super::{Judge, K, V, X};
use crate::wait::On;
use antt_matches::sem::{Ask, Client, Rho, SegEntry, Segment, Subject, Typed};
use antt_matches::stop::Stopped;
use antt_matches::why::Fault;
use antt_tree::looks::Looks;
use antt_values::cube::{FIELDS, INDICES};
use antt_values::hash::Map;
use antt_values::value::{Atom, Imm, OPEN, atom_bit};
use antt_values::{
    Binder, BlankId, ConId, Cx, DefId, Kind, Lenv, Levels, Machine, Name, Node, Puts, Reach, Run,
    Tag, Tm, Val, View,
};

/// The variables that may not be named.
#[derive(Default)]
pub struct Barred<'a> {
    levels: Vec<u32>,
    atoms: Vec<Atom>,
    flags: u64,
    /// `Some`: what does not unfold is barred too, but an axiom, and so are open blanks
    constants: Option<&'a dyn Looks>,
}

impl<'a> Barred<'a> {
    /// Each is a variable of terms, of the interval or of cofibrations.
    pub fn of(m: &Machine, vars: impl IntoIterator<Item = Val>) -> Barred<'a> {
        let mut it = Barred::default();
        for x in vars {
            match atom(x) {
                Some(a) => {
                    it.atoms.push(a);
                    it.flags |= atom_bit(a);
                }
                None => {
                    it.levels.push(m.aux(x));
                    it.flags |= OPEN;
                }
            }
        }
        it.levels.sort_unstable();
        it
    }

    pub fn and_constants(self, looks: &'a dyn Looks) -> Barred<'a> {
        Barred {
            constants: Some(looks),
            ..self
        }
    }
}

fn atom(v: Val) -> Option<Atom> {
    match (v.tag(), v.as_imm()) {
        (Tag::Dim, _) => v.atom(),
        (_, Some((Imm::CofVar, x))) => Some(x),
        _ => None,
    }
}

/// Where the last attempt ended.
#[derive(Clone, Copy)]
pub enum Ended {
    /// at this part, with its type if it is no type
    At(Val, Option<Val>),
    Waits(BlankId),
}

pub struct Walk<'w, 'h> {
    m: &'w mut Machine<'h>,
    reach: &'w mut Reach,
    barred: &'w Barred<'w>,
    named: Map<Val, bool>,
    found: Map<(Val, Val), Option<Val>>,
    ended: Option<Ended>,
    /// a clause that names a barred variable was left out
    dropped: bool,
}

/// In place of a type: the part is a type.
const SORT: Val = Val::NONE;
/// In place of a type: the part is what a frame eliminates.
const PRINCIPAL: Val = Val::STAR;

impl<'w, 'h> Walk<'w, 'h> {
    pub fn new(m: &'w mut Machine<'h>, reach: &'w mut Reach, barred: &'w Barred<'w>) -> Self {
        Walk {
            m,
            reach,
            barred,
            named: Map::default(),
            found: Map::default(),
            ended: None,
            dropped: false,
        }
    }

    /// The witness of `v` at `ty`, or of the type `v`.
    pub fn witness(&mut self, cx: Cx, v: Val, ty: Option<Val>) -> Result<Val, Ended> {
        let found = self.walk(cx, v, ty.unwrap_or(SORT));
        found.ok_or(self.ended.unwrap_or(Ended::At(v, ty)))
    }

    /// The same, where it is not known that there is one: what was left out must not matter.
    pub fn if_any(&mut self, cx: Cx, v: Val, ty: Option<Val>) -> Option<Val> {
        let found = self.witness(cx, v, ty).ok()?;
        let (depth, ty) = (cx.depth as usize, ty.unwrap_or(SORT));
        (!self.dropped || self.m.conv(depth, ty, v, found)).then_some(found)
    }

    /// Whether the value, as it is spelled, may name a barred variable.
    pub fn names(&mut self, v: Val) -> bool {
        if self.barred.constants.is_some()
            && v.tag() > Tag::Lit
            && v.tag() != Tag::Var
            && v.flags() != 0
            && !self.m.is_cof(v)
        {
            return true;
        }
        if v.flags() & self.barred.flags == 0 {
            return false;
        }
        if let Some(x) = atom(v) {
            return self.barred.atoms.contains(&x);
        }
        if v.tag() == Tag::Var {
            return self.barred.levels.binary_search(&self.m.aux(v)).is_ok();
        }
        let least = self.barred.levels.first();
        if v.flags() & self.barred.flags == OPEN
            && least.is_none_or(|&x| x >= self.m.reach(v, self.reach))
        {
            return false;
        }
        if let Some(&known) = self.named.get(&v) {
            return known;
        }
        self.m.deeper();
        let it = match self.m.kind(v) {
            Kind::Moved | Kind::Put => {
                let v = self.m.open(v);
                self.names(v)
            }
            Kind::DimClo => {
                let z = self.m.fresh(v.flags() | self.barred.flags);
                let v = self.m.app(v, Val::dim(z));
                self.names(v)
            }
            _ if let now = self.m.peek(v)
                && now != v =>
            {
                self.names(now)
            }
            Kind::Link => self.m.entries_from(v, 0).into_iter().any(|x| self.names(x)),
            _ => self.m.parts(v).iter().any(|p| self.names(p)),
        };
        self.named.insert(v, it);
        it
    }

    fn end<T>(&mut self, v: Val, ty: Val) -> Option<T> {
        let ty = (ty != SORT && ty != PRINCIPAL).then_some(ty);
        self.ended = Some(Ended::At(v, ty));
        None
    }

    fn walk(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Val> {
        if !self.names(v) {
            return Some(v);
        }
        let v = self.m.open(v);
        if !self.names(v) {
            return Some(v);
        }
        if let Some(&known) = self.found.get(&(v, ty)) {
            return known;
        }
        self.m.deeper();
        let found = match ty {
            SORT | PRINCIPAL => self.by_form(cx, v, ty),
            _ => self.by_type(cx, v, ty),
        };
        self.found.insert((v, ty), found);
        found
    }

    /// `body`, a value of `inner`, as a term.
    fn text(&mut self, inner: Cx, body: Val) -> Tm {
        self.m.quote(inner, body)
    }

    fn lam(&mut self, cx: Cx, binder: Binder, body: Tm) -> Val {
        let t = self.m.out().lam(Name(0), binder, body);
        self.m.eval_in(cx.env, t)
    }

    /// For each clause of `phi` that names no barred dimension: the clause, and what `part` gives under it.
    fn branches<const N: usize>(
        &mut self,
        cx: Cx,
        phi: Val,
        values: [Val; N],
        mut part: impl FnMut(&mut Self, Cx, [Val; N]) -> Option<Tm>,
    ) -> Option<Vec<(Val, Tm)>> {
        let mut all = Vec::new();
        for s in self.m.clauses(phi) {
            let clause = self.m.clause(s);
            if self.names(clause) {
                self.dropped = true;
            } else {
                let (inner, values) = (self.m.under(cx, s), values.map(|v| self.m.subst(v, s)));
                all.push((clause, part(self, inner, values)?));
            }
        }
        Some(all)
    }

    /// One term that is right under all the branches.
    fn joined(&mut self, cx: Cx, branches: &[(Val, Tm)]) -> Tm {
        match branches {
            [first, rest @ ..] if rest.iter().all(|it| it.1 == first.1) => first.1,
            _ => {
                let rows = branches.iter().map(|&(c, t)| [self.m.quote(cx, c), t]);
                let rows = Vec::from_iter(rows);
                self.m.out().mk(Node::Sys(&rows))
            }
        }
    }

    /// A partial element on `phi`, of the type that `ty` gives there.
    fn partial(
        &mut self,
        cx: Cx,
        phi: Val,
        [u, of]: [Val; 2],
        ty: impl Fn(&mut Machine<'h>, Val) -> Val,
    ) -> Option<Val> {
        if !self.names(u) {
            return Some(u);
        }
        let all = self.branches(cx, phi, [u, of], |w, inner, [u, of]| {
            let (u, ty) = (w.m.app(u, Val::STAR), ty(w.m, of));
            let u = w.walk(inner, u, ty)?;
            Some(w.text(inner, u))
        })?;
        let body = self.joined(cx, &all);
        let t = self.m.out().mk(Node::Delay(body));
        Some(self.m.eval_in(cx.env, t))
    }

    /// A function of a dimension, whose values have this type.
    fn line(&mut self, cx: Cx, line: Val, ty: Val) -> Option<Tm> {
        let (inner, z) = self.m.assume(cx, Val::INTERVAL);
        let at = self.m.app(line, z);
        let at = self.walk(inner, at, ty)?;
        Some(self.text(inner, at))
    }

    fn line_value(&mut self, cx: Cx, line: Val, ty: Val) -> Option<Val> {
        if !self.names(line) {
            return Some(line);
        }
        let body = self.line(cx, line, ty)?;
        Some(self.lam(cx, Binder::Dim, body))
    }

    /// φ, line, φ, line…: a tube for each branch.
    fn tubes(&mut self, cx: Cx, tubes: Run<'h>, ty: Val) -> Option<Vec<Val>> {
        let mut all = Vec::new();
        for k in (0..tubes.len()).step_by(2) {
            let (phi, line) = (tubes.get(k), tubes.get(k + 1));
            if !self.names(phi) && !self.names(line) {
                all.extend([phi, line]);
                continue;
            }
            let each = self.branches(cx, phi, [line, ty], |w, inner, [l, ty]| {
                w.line(inner, l, ty)
            });
            for (clause, body) in each? {
                all.extend([clause, self.lam(cx, Binder::Dim, body)]);
            }
        }
        Some(all)
    }

    /// A dimension, a cofibration or a proof.
    fn atomic(&mut self, v: Val) -> Option<Val> {
        let v = self.m.force(v);
        if !self.names(v) {
            return Some(v);
        }
        if !self.m.is_cof(v) {
            return self.end(v, SORT);
        }
        let clauses = Vec::from_iter(self.m.clauses(v));
        let clauses = Vec::from_iter(clauses.into_iter().map(|s| self.m.clause(s)));
        let kept = Vec::from_iter(clauses.into_iter().filter(|&c| !self.names(c)));
        self.dropped = true;
        Some(self.m.cof_any(kept))
    }

    fn atomics(&mut self, all: Run<'h>) -> Option<Vec<Val>> {
        all.iter().map(|r| self.atomic(r)).collect()
    }

    fn run(&mut self, all: impl IntoIterator<Item = Val>) -> Run<'h> {
        let all = self.m.mk_tuple(all);
        self.m.parts(all)
    }

    /// From the type alone, or as its introduction.
    fn by_type(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Val> {
        let d = self.m.force(ty);
        if matches!(d, Val::INTERVAL | Val::COF_SORT) {
            return self.atomic(v);
        }
        let p = |w: &Self, k| w.m.part(d, k);
        match self.m.kind_of(d) {
            Some(Kind::ProofSort) => Some(Val::STAR),
            Some(Kind::Pi) => {
                let dom = self.m.pi_dom(d);
                if self.m.kind_of(dom) == Some(Kind::ProofSort) {
                    let phi = self.m.part(dom, 0);
                    let (inner, _) = self.m.assume(cx, dom);
                    let all = self.branches(inner, phi, [v, d], |w, inner, [v, d]| {
                        let (at, cod) = (w.m.app(v, Val::STAR), w.m.pi_cod(d, Val::STAR));
                        let at = w.walk(inner, at, cod)?;
                        Some(w.text(inner, at))
                    })?;
                    let (phi, body) = (self.atomic(phi)?, self.joined(inner, &all));
                    let phi = self.text(cx, phi);
                    return Some(self.lam(cx, Binder::Proof(phi), body));
                }
                let (inner, x) = self.m.assume(cx, dom);
                let (at, cod) = (self.m.app(v, x), self.m.pi_cod(d, x));
                let at = self.walk(inner, at, cod)?;
                let body = self.text(inner, at);
                Some(self.lam(cx, binder_at(dom), body))
            }
            Some(Kind::Ext) => {
                let (inner, dims) = self.dims_of(cx, d);
                let (family, at) = (self.m.family(d, dims), self.m.ext_app(v, dims, d));
                let at = self.walk(inner, at, family)?;
                let body = self.text(inner, at);
                let t = dims
                    .iter()
                    .fold(body, |t, _| self.m.out().mk(Node::ExtLam(t)));
                Some(self.m.eval_in(cx.env, t))
            }
            Some(Kind::Sub) => {
                let inside = match p(self, 1) {
                    Val::TOP => self.m.app(p(self, 2), Val::STAR),
                    _ => self.m.out_s(v),
                };
                let inside = self.walk(cx, inside, p(self, 0))?;
                Some(self.m.mk(Kind::InS, 0, [inside]))
            }
            Some(Kind::RecTy | Kind::Record) => {
                let labels = self.m.labels(d);
                let names = self.m.terms.labels(labels);
                if !names.is_empty()
                    && v.tag() == Tag::Call
                    && self.barred.constants.is_none()
                    && let Some(call) = self.constant(cx, v)
                {
                    return Some(call);
                }
                let mut fields = Vec::new();
                for (k, &label) in names.iter().enumerate() {
                    let (field, ty) = (self.m.proj(v, label), self.m.field_type(d, v, k));
                    fields.push(self.walk(cx, field, ty)?);
                }
                Some(self.m.mk(Kind::Rec, labels.0, fields))
            }
            Some(Kind::V) => {
                let (r, a, b) = (self.atomic(p(self, 0))?, p(self, 1), p(self, 2));
                let (phi, whole) = (self.m.cof_eq(r, Val::ZERO), self.m.mk(Kind::Delay, 0, [v]));
                let u = self.partial(cx, phi, [whole, a], |m, a| m.app(a, Val::STAR))?;
                let there = self.m.vproj(r, a, b, p(self, 3), v);
                let there = self.walk(cx, there, b)?;
                let (whole, ty) = (self.m.vin(r, u, there), self.walk(cx, d, SORT)?);
                Some(self.m.typed(whole, ty))
            }
            Some(Kind::HComType) => {
                let (r, s) = (self.atomic(p(self, 0))?, self.atomic(p(self, 1))?);
                let tubes = self.m.parts(d).from(4);
                let cap = self.m.cap(r, s, p(self, 3), tubes, v);
                let cap = self.walk(cx, cap, p(self, 3))?;
                let (mut sides, whole) = (Vec::new(), self.m.mk(Kind::Delay, 0, [v]));
                for phi in tubes.iter().step_by(2) {
                    let phi = self.atomic(phi)?;
                    sides.extend([phi, self.partial(cx, phi, [whole, d], |_, d| d)?]);
                }
                let sides = self.run(sides);
                let (whole, ty) = (self.m.mk_box(r, s, cap, sides), self.walk(cx, d, SORT)?);
                Some(self.m.typed(whole, ty))
            }
            _ => self.by_form(cx, v, d),
        }
    }

    fn dims_of(&mut self, mut cx: Cx, ext: Val) -> (Cx, Run<'h>) {
        let Node::Ext(n, ..) = self.m.terms.node(self.m.text_in(ext)) else {
            unreachable!("an extension type")
        };
        let mut dims = Vec::new();
        for _ in 0..n {
            let z;
            (cx, z) = self.m.assume(cx, Val::INTERVAL);
            dims.push(z);
        }
        (cx, self.run(dims))
    }

    /// Arguments, each at its domain.
    fn arguments(&mut self, cx: Cx, mut ty: Val, args: Run<'h>) -> Option<Vec<Val>> {
        let last = (0..args.len()).rposition(|k| self.names(args.get(k)));
        let mut all = args.to_vec();
        for arg in &mut all[..last.map_or(0, |k| k + 1)] {
            let pi = self.m.force(ty);
            let dom = self.m.pi_dom(pi);
            ty = self.m.pi_cod(pi, *arg);
            *arg = self.walk(cx, *arg, dom)?;
        }
        Some(all)
    }

    /// A definition, a declared type or an eliminator at arguments.
    fn constant(&mut self, cx: Cx, v: Val) -> Option<Val> {
        let (ty, args) = self.m.function(v);
        let new = self.arguments(cx, ty, args)?;
        let (kind, parts) = (self.m.kind(v), self.m.parts(v));
        let front = parts.to(parts.len() - args.len());
        Some(match kind {
            Kind::Call | Kind::Op | Kind::Rigid => {
                let new = self.run(new);
                self.m
                    .call(DefId(self.m.aux(v)), Lenv::of(front.get(0)), new)
            }
            _ => self.m.like(v, front.iter().chain(new)),
        })
    }

    /// Entries of the telescope `which` of a record or data type.
    fn entries(&mut self, cx: Cx, ty: Val, which: u32, all: Run<'h>) -> Option<Vec<Val>> {
        let each = |k| {
            let entry = all.get(k);
            if !self.names(entry) {
                return Some(entry);
            }
            let of = self.m.entry_type(ty, which, k, |_, j| all.get(j));
            self.walk(cx, entry, of)
        };
        (0..all.len()).map(each).collect()
    }

    /// By the value's own form; failing that, one layer down.
    fn by_form(&mut self, cx: Cx, v: Val, d: Val) -> Option<Val> {
        if let Some(found) = self.by_parts(cx, v, d) {
            return Some(found);
        }
        let next = if v.waits() {
            self.m.step(v)
        } else {
            self.m.force(v)
        };
        if next == v {
            return None;
        }
        self.walk(cx, next, d)
    }

    fn by_parts(&mut self, cx: Cx, v: Val, d: Val) -> Option<Val> {
        use Kind::*;
        let Some(kind) = self.m.kind_of(v) else {
            return self.atomic(v);
        };
        let (parts, aux) = (self.m.parts(v), self.m.aux(v));
        let p = |k| parts.get(k);
        match kind {
            Var => self.end(v, d),
            Blank => {
                self.ended = self.m.blocker(v).map(Ended::Waits).or(self.ended);
                None
            }
            Call | Op | Rigid
                if (self.barred.constants)
                    .is_some_and(|it| !it.is_an_axiom(self.m.outer_id(aux).1)) =>
            {
                self.end(v, d)
            }
            Call | Op | Rigid | Data | Record => self.constant(cx, v),
            App | Proj | ExtApp | OutS | VProj | Cap | Elim => {
                let on = self.m.open(p(0));
                if !on.neutral() {
                    return None;
                }
                let Some(new) = self.walk(cx, on, PRINCIPAL) else {
                    if let (Some(Ended::At(_, None)), false) = (self.ended, d == PRINCIPAL) {
                        return self.end(v, d);
                    }
                    return None;
                };
                Some(match kind {
                    App => {
                        let ty = self.m.type_of(on);
                        let args = self.arguments(cx, ty, parts.from(1))?;
                        self.m.apps(new, args)
                    }
                    Proj => self.m.proj(new, Name(aux)),
                    ExtApp => {
                        let dims = self.atomics(parts.from(1))?;
                        let dims = self.run(dims);
                        self.m.ext_app(new, dims, Val::NONE)
                    }
                    OutS => self.m.out_s(new),
                    VProj => {
                        let [r, a, b, e] = self.v_parts(cx, parts.from(1))?;
                        self.m.vproj(r, a, b, e, new)
                    }
                    Cap => {
                        let (r, s) = (self.atomic(p(1))?, self.atomic(p(2))?);
                        let ty = self.walk(cx, p(3), SORT)?;
                        let tubes = self.tubes(cx, parts.from(4), SORT)?;
                        let tubes = self.run(tubes);
                        self.m.cap(r, s, ty, tubes, new)
                    }
                    _ => {
                        let whole = self.m.elim_whole(v, 0);
                        let whole = self.constant(cx, whole)?;
                        self.m.app(whole, new)
                    }
                })
            }
            Coe | StuckCoe | FCoe => {
                let (r, s) = (self.atomic(p(0))?, self.atomic(p(1))?);
                let (line, from) = (self.line_value(cx, p(2), SORT)?, self.m.app(p(2), r));
                let arg = self.walk(cx, p(3), from)?;
                Some(match kind {
                    FCoe => self.m.fcoe(r, s, line, arg),
                    _ => self.m.coe(r, s, line, arg),
                })
            }
            TCoe | StuckTCoe => {
                let (r, s) = (self.atomic(p(0))?, self.atomic(p(1))?);
                let (inner, z) = self.m.assume(cx, Val::INTERVAL);
                let sort = self.m.app(p(2), z);
                let sort = self.at_its_parameters(sort);
                let sort = self.constant(inner, sort)?;
                let sort = self.text(inner, sort);
                let (line, from) = (self.lam(cx, Binder::Dim, sort), self.m.app(p(2), r));
                let from = self.at_its_parameters(from);
                let indices = self.entries(cx, from, INDICES, parts.from(4))?;
                let from = self.m.apps(from, parts.from(4).iter());
                let (arg, indices) = (self.walk(cx, p(3), from)?, self.run(indices));
                Some(self.m.tcoe(r, s, line, indices, arg))
            }
            HCom | StuckHCom | FHCom | HComType => {
                let (r, s) = (self.atomic(p(0))?, self.atomic(p(1))?);
                let of = if kind == FHCom && d != PRINCIPAL {
                    d
                } else {
                    p(2)
                };
                let (ty, cap) = (self.walk(cx, of, SORT)?, self.walk(cx, p(3), of)?);
                let tubes = self.tubes(cx, parts.from(4), of)?;
                let tubes = self.run(tubes);
                Some(self.m.hcom(r, s, ty, cap, tubes))
            }
            Con if self.m.kind_of(d) == Some(Data) => {
                let at = self.m.con_ref(ConId(aux)).at;
                let fields = self.entries(cx, d, at, parts)?;
                let fields = self.run(fields);
                Some(self.m.con(ConId(aux), fields))
            }
            PathCon if self.m.kind_of(d) == Some(Data) => {
                let (at, fields, dims) = self.m.path_parts(v);
                let (former, _) = self.m.function(d);
                let mut all = self.arguments(cx, former, self.m.params(d))?;
                all.extend(self.entries(cx, d, at, fields)?);
                all.extend(self.atomics(dims)?);
                let all = self.run(all);
                Some(
                    self.m
                        .path_con(ConId(aux), Lenv::of(self.m.part(d, 0)), all),
                )
            }
            V => {
                let [r, a, b, e] = self.v_parts(cx, parts)?;
                Some(self.m.v_type(r, a, b, e))
            }
            ProofSort => {
                let phi = self.atomic(p(0))?;
                Some(self.m.mk(ProofSort, 0, [phi]))
            }
            CofEq | CofAnd | CofOr => self.atomic(v),
            Sub => {
                let (a, phi) = (self.walk(cx, p(0), SORT)?, self.atomic(p(1))?);
                let u = self.partial(cx, p(1), [p(2), p(0)], |_, a| a)?;
                Some(self.m.mk(Sub, 0, [a, phi, u]))
            }
            Pi => {
                let dom = self.m.pi_dom(v);
                let (inner, x) = self.m.assume(cx, dom);
                let cod = if self.m.kind_of(dom) == Some(ProofSort) {
                    let phi = self.m.part(dom, 0);
                    let all = self.branches(inner, phi, [v], |w, inner, [v]| {
                        let cod = w.m.pi_cod(v, Val::STAR);
                        let cod = w.walk(inner, cod, SORT)?;
                        Some(w.text(inner, cod))
                    })?;
                    self.joined(inner, &all)
                } else {
                    let cod = self.m.pi_cod(v, x);
                    let cod = self.walk(inner, cod, SORT)?;
                    self.text(inner, cod)
                };
                let dom = self.walk(cx, dom, SORT)?;
                let (dom, name) = (self.text(cx, dom), self.m.terms.binder(self.m.text_in(v)));
                let t = self.m.out().pi(name, dom, cod);
                Some(self.m.eval_in(cx.env, t))
            }
            RecTy => {
                let (labels, mut inner) = (self.m.labels(v), cx);
                let (mut earlier, mut fields) = (Vec::new(), Vec::new());
                for k in 0..self.m.terms.labels(labels).len() {
                    let field = self.m.entry_type(v, FIELDS, k, |_, j| earlier[j]);
                    let witness = self.walk(inner, field, SORT)?;
                    let x;
                    fields.push(self.text(inner, witness));
                    (inner, x) = self.m.assume(inner, field);
                    earlier.push(x);
                }
                let t = self.m.out().mk(Node::RecTy(labels, &fields));
                Some(self.m.eval_in(cx.env, t))
            }
            Ext => {
                let (inner, dims) = self.dims_of(cx, v);
                let (family, faces) = (self.m.family(v, dims), self.m.boundary(v, dims));
                let mut rows = Vec::new();
                for k in (0..faces.len()).step_by(2) {
                    let there = [faces.get(k + 1), family];
                    let each = self.branches(inner, faces.get(k), there, |w, cx, [u, ty]| {
                        let u = w.m.app(u, Val::STAR);
                        let u = w.walk(cx, u, ty)?;
                        Some(w.text(cx, u))
                    });
                    for (clause, u) in each? {
                        rows.push([self.text(inner, clause), u]);
                    }
                }
                let family = self.walk(inner, family, SORT)?;
                let family = self.text(inner, family);
                let t = self.m.out().mk(Node::Ext(dims.len() as u32, family, &rows));
                Some(self.m.eval_in(cx.env, t))
            }
            _ => self.end(v, d),
        }
    }

    /// A family, less the indices that the line of a `tcoe` may have and does not read.
    fn at_its_parameters(&mut self, sort: Val) -> Val {
        let sort = self.m.force(sort);
        let View::Data(d, k, lv, _) = self.m.view(sort) else {
            return sort;
        };
        let former = self.m.reference(Node::Data(d, k, lv.levels()));
        let former = self.m.closed(Lenv::new(Levels::NONE, lv.held()), former);
        self.m.apps(former, self.m.params(sort).iter())
    }

    /// [r, A, B, e]
    fn v_parts(&mut self, cx: Cx, parts: Run<'h>) -> Option<[Val; 4]> {
        let [r, a, b, e] = [0, 1, 2, 3].map(|k| parts.get(k));
        let (r, sides) = (self.atomic(r)?, self.m.mk_tuple([a, b]));
        let phi = self.m.cof_eq(r, Val::ZERO);
        let e = self.partial(cx, phi, [e, sides], |m, sides| {
            let a = m.app(m.part(sides, 0), Val::STAR);
            m.equiv_type(a, m.part(sides, 1))
        })?;
        let a = self.partial(cx, phi, [a, a], |_, _| SORT)?;
        Some([r, a, self.walk(cx, b, SORT)?, e])
    }
}

fn binder_at(dom: Val) -> Binder {
    match dom {
        Val::INTERVAL => Binder::Dim,
        Val::COF_SORT => Binder::Cof,
        _ => Binder::Term,
    }
}

impl Judge<'_, '_, '_> {
    /// The value at a face may name a hypothesis that is no entry, and is not bound again where its type moves: it is written without
    /// it, if it can be.
    pub fn without_what_stays_behind(&mut self, v: Val, rho: &Rho<K>) -> Val {
        if self.hypotheses.is_empty() {
            return v;
        }
        let (mut moved, mut behind) = (Puts::default(), Vec::new());
        for &(x, _) in rho.puts() {
            moved.add(self.el.m, self.bound(x).val, Val::NONE);
        }
        for &h in &self.hypotheses {
            let (h, el) = ((h, self.bound(h).val), &mut *self.el);
            let (ty, reach) = (el.m.type_of(h.1), &mut el.matches.reach);
            if rho.puts().iter().all(|it| it.0 != h.0)
                && el
                    .m
                    .names_one_of(ty, &moved, reach, &mut Default::default())
            {
                behind.push(h.1);
            }
        }
        self.without_these(v, behind)
    }

    /// The value at a face, as a type writes it: with no hypothesis of the match.
    pub fn value_at_a_face(&mut self, v: Val) -> Val {
        let all = Vec::from_iter(self.hypotheses.iter().map(|&h| self.bound(h).val));
        let v = if v.waits() {
            self.without_these(v, all)
        } else {
            v
        };
        self.computed(v, &mut Map::default())
    }

    fn without_these(&mut self, v: Val, hypotheses: Vec<Val>) -> Val {
        let (barred, v) = (Barred::of(self.el.m, hypotheses), self.el.m.open(v));
        if !v.neutral() || !Walk::new(self.el.m, &mut self.el.matches.reach, &barred).names(v) {
            return v;
        }
        let ty = self.el.m.type_of(v);
        let mut walk = Walk::new(self.el.m, &mut self.el.matches.reach, &barred);
        walk.witness(self.cx.k, v, Some(ty)).unwrap_or(v)
    }

    pub fn witness(
        &mut self,
        of: Subject<V>,
        before: X,
        from: &Segment<K>,
        client: Client,
    ) -> Ask<V> {
        self.going()?;
        let (value, ty) = match of {
            Subject::Type(ty) => (ty, None),
            Subject::Value(it) => (it.value, Some(self.amb(it.ty.val))),
        };
        let binders = from.entries.iter().flat_map(|entry| match entry {
            SegEntry::Variable(x) => vec![(x.var, x.value)],
            SegEntry::Cube(dims) => dims.clone(),
        });
        let (binders, v) = (Vec::from_iter(binders), self.amb(value.val));
        let barred = Barred::of(self.el.m, binders.iter().map(|x| x.1.val));
        let mut walk = Walk::new(self.el.m, &mut self.el.matches.reach, &barred);
        match walk.witness(self.cx.k, v, ty) {
            Ok(found) if found == v => Ok(v.into()),
            Ok(found) if !walk.names(found) => Ok(found.into()),
            Ok(found) => self.stop(Stopped::internal(Fault::WitnessNames {
                witness: typed(found, ty),
                names: before,
            })),
            Err(Ended::Waits(b)) => self.waits(On::Blank(b)),
            Err(Ended::At(part, at)) => self.stop(Stopped::internal(Fault::NoWitness {
                value: typed(v, ty),
                before,
                client,
                part: typed(part, at),
                headed_by: None,
            })),
        }
    }
}

fn typed(value: Val, ty: Option<Val>) -> Typed<V> {
    let (value, ty) = (value.into(), ty.unwrap_or(value).into());
    Typed { value, ty }
}
