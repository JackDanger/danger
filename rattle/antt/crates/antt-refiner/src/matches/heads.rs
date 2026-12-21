// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The judgments (matches 2, 19.2). None solves a blank.

use super::{Judge, K, V, X};
use crate::unify::Asked;
use crate::wait::On;
use antt_matches::sem::*;
use antt_values::cube::{FIELDS, INDICES};
use antt_values::shape::referent;
use antt_values::{
    ConId, DefId, Kind, Lenv, Levels, Machine, Name, Node, Open, Scope, Tag, Tm, Val, View,
};

impl Judge<'_, '_, '_> {
    pub fn answer(&mut self, asked: Asked) -> Ask<bool> {
        match asked {
            Asked::Yes => Ok(true),
            Asked::No => Ok(false),
            Asked::Waits(on) => self.waits(on),
        }
    }

    pub fn converts(&mut self, ty: Option<Val>, a: Val, b: Val) -> Ask<bool> {
        self.going()?;
        let (ty, a, b) = (ty.map(|ty| self.amb(ty)), self.amb(a), self.amb(b));
        if a == b {
            return Ok(true);
        }
        let mut asked = self.el.ask(self.cx, ty, a, b);
        // (a blank at an empty type is given no element, so it is waited for)
        let m = &mut *self.el.m;
        if asked == Asked::Yes
            && !m.reads_empty_types
            && m.open_in(a).max(m.open_in(b)) == Open::Terms
        {
            m.reads_empty_types = true;
            if let waits @ Asked::Waits(_) = self.el.ask(self.cx, ty, a, b) {
                asked = waits;
            }
            self.el.m.reads_empty_types = false;
        }
        self.answer(asked)
    }

    /// The head form, which is not stuck on a blank.
    pub fn head(&mut self, v: Val) -> Ask<Val> {
        self.going()?;
        let v = self.amb(v);
        let v = self.el.m.former(v);
        match self.el.m.blocker(v) {
            Some(b) => self.waits(On::Blank(b)),
            None => Ok(v),
        }
    }

    pub fn one_element(&mut self, ty: Val) -> Ask<bool> {
        let outer = std::mem::replace(&mut self.el.m.reads_empty_types, true);
        let one = self.scope(|j| {
            let [x, y] = [(); 2].map(|()| j.binder(ty, Hint::Nothing).1.val);
            j.converts(Some(ty), x, y)
        });
        self.el.m.reads_empty_types = outer;
        one
    }

    /// Values along a telescope that stands under `before`, each with its type.
    pub fn typed(
        &mut self,
        lv: Lenv,
        before: &[Val],
        tele: &[Tm],
        values: &[Val],
    ) -> Vec<Typed<V>> {
        let all = [before, values].concat();
        let each = |(k, (&ty, &value)): (usize, (&Tm, &Val))| {
            let ty = self
                .el
                .m
                .later_with(Scope::empty(lv), &all[..before.len() + k], ty);
            Typed {
                value: value.into(),
                ty: ty.into(),
            }
        };
        tele.iter().zip(values).enumerate().map(each).collect()
    }

    pub fn type_head(&mut self, ty: Val) -> Ask<TypeHead<K>> {
        if let Some((at, t)) = self.rest_of_a_method(ty)
            && let Node::Pi(dom, _) = self.el.m.node(t)
        {
            self.going()?;
            let dom = self.el.m.eval_in(at, dom);
            let dom = Dom::Term(self.amb(dom).into());
            return Ok(TypeHead::Pi { dom, cod: ty });
        }
        let ty = self.by_its_clauses(ty);
        let ty = self.head(ty)?;
        let m = &mut *self.el.m;
        Ok(match m.view(ty) {
            View::Type(_) => TypeHead::Universe,
            View::Interval | View::CofSort | View::ProofSort(_) => TypeHead::Former,
            View::Data(d, sort, lv, all) => {
                let (params, tele, all) = (&m.data(d).params, m.tele(ty, INDICES), all.to_vec());
                let (ps, indices) = all.split_at(params.len());
                TypeHead::Data {
                    sort: (d, sort),
                    levels: m.terms.levels(lv.levels()).to_vec(),
                    indices: self.typed(lv, ps, tele, indices),
                    ps: self.typed(lv, &[], params, ps),
                }
            }
            view @ (View::Record(..) | View::RecTy(..)) => {
                let fields = m.terms.labels(m.labels(ty)).to_vec();
                let (of, len) = (TeleOf::Record(ty.into()), fields.len());
                let declared = match view {
                    View::Record(r, lv, ps) => {
                        let params = &m.record(r).params;
                        Some((r, self.typed(lv, &[], params, &ps.to_vec())))
                    }
                    _ => None,
                };
                let tele = Tele { of, len };
                TypeHead::Record {
                    fields,
                    tele,
                    declared,
                }
            }
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let dom = match m.view(dom) {
                    View::Interval => Dom::Dimension,
                    View::CofSort => Dom::Cofibration(dom.into()),
                    View::ProofSort(face) => Dom::Proof(dom.into(), face),
                    _ => Dom::Term(dom.into()),
                };
                TypeHead::Pi { dom, cod: ty }
            }
            View::Ext(dims, ..) => TypeHead::Ext {
                dims: dims as usize,
            },
            View::Sub(..) => TypeHead::Subtype,
            _ => TypeHead::Stuck,
        })
    }

    /// A variable of the match, or a path of projections on one, as it stands.
    fn as_a_component(&self, mut v: Val) -> Option<(X, Vec<Name>)> {
        let mut path = Vec::new();
        while self.kind(v)? == Kind::Proj {
            path.push(Name(self.el.m.aux(v)));
            v = self.el.m.part(v, 0);
        }
        path.reverse();
        let x = self
            .own_at(self.el.m.aux(v))
            .filter(|_| v.tag() == Tag::Var)?;
        Some((x, path))
    }

    pub fn value_head(&mut self, Typed { value, ty }: Typed<V>) -> Ask<ValueHead<K>> {
        let (v, ty) = (self.head(value.val)?, self.head(ty.val)?);
        if let Some(written) = self.as_written(value, v, ty) {
            return Ok(written);
        }
        let found = |(x, path): (X, Vec<Name>)| match path.is_empty() {
            true => ValueHead::Variable(x),
            false => ValueHead::Component { of: x, path },
        };
        if let View::CofVar(x) = self.el.m.view(v) {
            return Ok(self.own_at(x).map_or(ValueHead::Other, ValueHead::Variable));
        }
        if let Some(it) = self.as_a_component(v) {
            return Ok(found(it));
        }
        match self.kind(ty) {
            Some(Kind::Data) => match self.kind(v) {
                Some(Kind::PathCon) => {
                    let (con, (_, fields, dims)) =
                        (ConId(self.el.m.aux(v)), self.el.m.path_parts(v));
                    Ok(self.path_con_head(
                        con,
                        ty,
                        fields.iter().chain(dims.iter()).map(V::from).collect(),
                    ))
                }
                _ if v.neutral() || v.tag() == Tag::Obj => Ok(ValueHead::Other),
                _ => {
                    let (con, fields) = self.el.m.as_con(v).expect("a constructor");
                    let fields = self.fields_at(con, ty, &fields.to_vec());
                    Ok(ValueHead::Con { con, fields })
                }
            },
            Some(
                Kind::Pi
                | Kind::Record
                | Kind::RecTy
                | Kind::Ext
                | Kind::Sub
                | Kind::V
                | Kind::HComType,
            ) => Ok(self.up_to_eta(v, ty)?.map_or(ValueHead::Other, found)),
            _ => Ok(ValueHead::Other),
        }
    }

    /// A path constructor is a head only at dimensions of the match's own.
    fn path_con_head(&mut self, con: ConId, ty: Val, all: Vec<V>) -> ValueHead<K> {
        let (fields, dims) = all.split_at(self.con_decl(con).fields.len());
        if !dims
            .iter()
            .all(|r| r.val.atom().is_some_and(|x| self.own_at(x).is_some()))
        {
            return ValueHead::Other;
        }
        let typed = self.fields_at(con, ty, &super::vals(fields));
        let types = typed
            .iter()
            .map(|it| it.ty)
            .chain(std::iter::repeat(Val::INTERVAL.into()));
        let fields = all
            .iter()
            .zip(types)
            .map(|(&value, ty)| Typed { value, ty })
            .collect();
        ValueHead::PathCon { con, fields }
    }

    pub fn fields_at(&mut self, con: ConId, ty: Val, fields: &[Val]) -> Vec<Typed<V>> {
        let (lv, ps) = (
            Lenv::of(self.el.m.part(ty, 0)),
            self.el.m.params(ty).to_vec(),
        );
        let tele = self.el.m.tele(ty, self.el.m.con_ref(con).at);
        self.typed(lv, &ps, tele, fields)
    }

    /// The variable or component that `v` is by η. It heads what `v` comes to at the first part of the type that has no η.
    fn up_to_eta(&mut self, v: Val, ty: Val) -> Ask<Option<(X, Vec<Name>)>> {
        let depth = self.cx.depth();
        let Some(mut spine) = self.scope(|j| j.first_part(v, ty))? else {
            return Ok(None);
        };
        let mut frames = Vec::new();
        while spine.stuck() && self.kind(spine).is_some_and(|kind| kind.tag() == Tag::Flex) {
            frames.push(spine);
            spine = self.el.m.part(spine, 0);
        }
        if spine.tag() != Tag::Var || self.el.m.aux(spine) >= depth {
            return Ok(None);
        }
        frames.push(spine);
        for candidate in frames.into_iter().rev() {
            let Some(it) = self.as_a_component(candidate) else {
                break;
            };
            let candidate = (it.1.iter()).fold(self.bound(it.0).val, |v, &f| self.el.m.proj(v, f));
            let its = self.el.m.type_of(candidate);
            let outer = std::mem::replace(&mut self.el.m.reads_empty_types, true);
            let is = (self.converts(None, its, ty))
                .and_then(|is| Ok(is && self.converts(Some(ty), v, candidate)?));
            self.el.m.reads_empty_types = outer;
            if is? {
                return Ok(Some(it));
            }
        }
        Ok(None)
    }

    fn first_part(&mut self, v: Val, ty: Val) -> Ask<Option<Val>> {
        self.el.m.meter.probe();
        let ty = self.head(ty)?;
        let p = |j: &Self, k| j.el.m.part(ty, k);
        let (v, ty) = match self.kind(ty) {
            Some(Kind::Pi) => {
                let dom = self.el.m.pi_dom(ty);
                if self.kind(dom) == Some(Kind::ProofSort) {
                    for s in self.el.m.clauses(self.el.m.part(dom, 0)) {
                        let [v, ty] = [v, ty].map(|it| self.el.m.subst(it, s));
                        let (v, ty) =
                            (self.el.m.app(v, Val::STAR), self.el.m.pi_cod(ty, Val::STAR));
                        if let found @ Some(_) = self.first_part(v, ty)? {
                            return Ok(found);
                        }
                    }
                    return Ok(None);
                }
                let x = self.binder(dom, Hint::Nothing).1.val;
                (self.el.m.app(v, x), self.el.m.pi_cod(ty, x))
            }
            Some(Kind::Record | Kind::RecTy) => {
                let labels = self.el.m.terms.labels(self.el.m.labels(ty));
                for (k, &label) in labels.iter().enumerate() {
                    let (field, its) = (self.el.m.proj(v, label), self.el.m.field_type(ty, v, k));
                    if let found @ Some(_) = self.first_part(field, its)? {
                        return Ok(found);
                    }
                }
                return Ok(None);
            }
            Some(Kind::Ext) => {
                let dims = self.fresh_dims(&vec![Hint::Nothing; self.el.m.binds(ty)]);
                let dims = self
                    .el
                    .m
                    .run_of(&Vec::from_iter(dims.iter().map(|i| i.1.val)));
                if self.el.m.on_a_face(ty, dims).is_some() {
                    return Ok(None);
                }
                (self.el.m.ext_app(v, dims, ty), self.el.m.family(ty, dims))
            }
            Some(Kind::Sub) if p(self, 1) == Val::TOP => return Ok(None),
            Some(Kind::Sub) => (self.el.m.out_s(v), p(self, 0)),
            Some(Kind::V) => (
                self.el
                    .m
                    .vproj(p(self, 0), p(self, 1), p(self, 2), p(self, 3), v),
                p(self, 2),
            ),
            Some(Kind::HComType) => {
                let tubes = self.el.m.parts(ty).from(4);
                (
                    self.el.m.cap(p(self, 0), p(self, 1), p(self, 3), tubes, v),
                    p(self, 3),
                )
            }
            _ => return self.head(v).map(Some),
        };
        self.first_part(v, ty)
    }

    /// The value as a neutral (matches 2.3b). `parts`: with the parts of its spine.
    pub fn neutral(&mut self, v: Val, parts: bool) -> Ask<Option<Neutral<K>>> {
        let (mut v, mut frames) = (self.head(v)?, Vec::new());
        while v.stuck() && matches!(self.kind(v), Some(Kind::App | Kind::Proj | Kind::Elim)) {
            frames.push(v);
            v = self.el.m.part(v, 0);
        }
        let at_the_head = match self.kind(v) {
            Some(Kind::Var) => match self.own_at(self.el.m.aux(v)) {
                None => return Ok(None),
                x => x,
            },
            Some(Kind::Rigid) if self.is_an_axiom(DefId(self.el.m.aux(v))) => {
                frames.push(v);
                None
            }
            _ => return Ok(None),
        };
        let bare =
            |j: &Self, f: Val| j.el.m.kind(f) == Kind::Proj || f == v && j.el.m.parts(v).len() == 1;
        let projections_only = frames.iter().all(|&f| bare(self, f));
        let mut along_the_spine = Vec::new();
        for frame in frames.into_iter().rev().filter(|_| parts) {
            let (applied, skip) = match self.el.m.kind(frame) {
                Kind::Proj => continue,
                Kind::Elim => {
                    let part = self.el.m.elim_part(self.el.m.part(frame, 1), None);
                    (part, self.el.m.params(part).len())
                }
                _ => (frame, 0),
            };
            let (mut ty, args) = self.el.m.function(applied);
            for (k, arg) in args.iter().enumerate() {
                ty = self.head(ty)?;
                let dom = self.el.m.pi_dom(ty);
                let binder = matches!(dom, Val::INTERVAL | Val::COF_SORT) || arg == Val::STAR;
                if !binder && k >= skip {
                    along_the_spine.push(Typed {
                        value: arg.into(),
                        ty: dom.into(),
                    });
                }
                ty = self.el.m.pi_cod(ty, arg);
            }
        }
        Ok(Some(Neutral {
            at_the_head,
            along_the_spine,
            projections_only,
        }))
    }

    fn is_an_axiom(&mut self, d: DefId) -> bool {
        self.el.looks.is_an_axiom(self.el.m.outer_id(d.0).1)
    }

    /// A call of `λ ā. let e = elim X P m̄ in λ b̄. e x b̄′` at a constructor is its case, with calls for the hypotheses (matches 2.2).
    fn by_its_clauses(&mut self, mut ty: Val) -> Val {
        loop {
            ty = self.amb(ty);
            ty = self.el.m.to_call(ty);
            match self.by_its_clause(ty) {
                Some(next) => ty = next,
                None if ty.tag() == Tag::Call => ty = self.el.m.step(ty),
                None => return ty,
            }
        }
    }

    fn by_its_clause(&mut self, call: Val) -> Option<Val> {
        let m = &mut *self.el.m;
        let View::Call(d, lv, args) = m.view(call) else {
            return None;
        };
        let (terms, mut body, mut proofs) = (m.terms, m.body_text(d, lv.held())?, 0);
        // (a sealed function's body is its holder at the proof)
        if let Some((holder, star)) = referent(terms, body).filter(|_| m.is_sealed(d)) {
            (body, proofs) = (
                m.body_text(terms.def(holder)?.0, lv.held())?,
                u32::from(star),
            );
        }
        let (outer, body) = terms.lams(body);
        let outer = outer.checked_sub(proofs)?;
        let Node::Let(_, cases, body) = terms.node(body) else {
            return None;
        };
        let ((_, 0, shared), (inner, body)) = (terms.cases(cases)?, terms.lams(body)) else {
            return None;
        };
        let (e, passed) = terms.app(body)?;
        let passed = passed.iter().map(|&x| inner.checked_sub(1 + terms.var(x)?));
        let (passed, args) = (passed.collect::<Option<Vec<_>>>()?, args.to_vec());
        let each_once = passed.len() == inner as usize && (0..inner).all(|k| passed.contains(&k));
        (terms.var(e) == Some(inner) && each_once && args.len() == (outer + inner) as usize)
            .then_some(())?;
        let (before, rest) = args.split_at(outer as usize);
        let on = m.force(rest[passed[0] as usize]);
        let (c, fields) = m.as_con(on)?;
        let (_, data, _, info) = m.con_of(c);
        (data.sorts.len() == 1 && data.cons.iter().all(|c| c.dims == 0)).then_some(())?;
        let mut given = Vec::new();
        for (field, rec) in fields.iter().zip(&info.recs) {
            given.push(field);
            let Some(rec) = rec else {
                continue;
            };
            // λ w̄ b̄′. f ā b̄, with the field at w̄ for x; under ā and the field; less the λs that η takes away
            let kept = (1..inner)
                .rev()
                .take_while(|&k| passed[k as usize] == k)
                .count() as u32;
            let (takes, head) = (inner - 1 - kept, m.reference(Node::Def(d, lv.levels())));
            let depth = outer + 1 + rec.doms + takes;
            let var = |m: &mut Machine, level: u32| m.out().var(depth - 1 - level);
            let (r, ws) = (
                var(m, outer),
                Vec::from_iter((0..rec.doms).map(|k| var(m, outer + 1 + k))),
            );
            let part = m.out().app(r, &ws);
            let mut all = Vec::from_iter((0..outer).map(|k| var(m, k)));
            for k in 0..inner - kept {
                let at = passed.iter().position(|&it| it == k).expect("each once") as u32;
                all.push(if at == 0 {
                    part
                } else {
                    var(m, outer + rec.doms + at)
                });
            }
            let call = m.out().app(head, &all);
            let call = m.out().lams(rec.doms + takes, call);
            let at = Scope::empty(Lenv::new(Levels::NONE, lv.held()));
            given.push(m.eval_with(at, &[before, &[field]].concat(), call));
        }
        let method = shared[data.params.len() + 1 + m.con_ref(c).at as usize];
        let method = m.eval_with(Scope::empty(lv), before, method);
        given.extend(passed[1..].iter().map(|&k| rest[k as usize]));
        Some(m.apps(method, given))
    }

    pub fn record_value(&mut self, ty: Val, fields: &[Val]) -> Val {
        let ty = self.amb(ty);
        let ty = self.el.m.former(ty);
        let labels = self.el.m.labels(ty);
        self.el.m.mk(Kind::Rec, labels.0, fields.iter().copied())
    }

    /// The type of the record's field number `earlier.len()`.
    pub fn field_after(&mut self, ty: Val, earlier: &[Val]) -> Val {
        self.el
            .m
            .entry_type(ty, FIELDS, earlier.len(), |_, k| earlier[k])
    }
}
