// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms at closed types for check.rs, by computation: functions by tables, proofs of orders, and refutations.

use super::check::{Hint, Trial};
use super::proof::V;
use super::read::quoted;
use super::sums::added_up;
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use crate::omega::write::{self, Exs};
use antt_values::cube::FIELDS;
use antt_values::value::OPEN;
use antt_values::{Binder, ConId, Cx, DataId, Level, Node, Scope, Tm, Val, View};
use std::collections::BTreeMap;

/// Under more variables than this, a table only tells its rows apart.
const FAR: u32 = 200;

/// Closed values for the subjects, and the closed term that they get.
pub type Row = (Vec<Val>, Tm);

/// What a table ends in: a closed type with its level, and the term for all that no row names.
#[derive(Clone, Copy)]
pub struct End {
    pub ty: Tm,
    pub level: Level,
    pub otherwise: Tm,
    /// the table has only to tell the rows apart
    pub loose: bool,
}

pub fn is_closed(v: Val) -> bool {
    v.flags() & OPEN == 0
}

impl Trial<'_, '_, '_, '_> {
    pub fn mk(&mut self, node: Node) -> Tm {
        self.s.tc.mk(node)
    }

    pub fn force(&mut self, v: Val) -> Val {
        self.s.force(v)
    }

    /// The number, through a row of `suc`.
    pub fn numeral(&mut self, mut v: Val) -> Option<Int> {
        let mut above = Int::ZERO;
        loop {
            v = self.force(v);
            match self.s.view(v) {
                View::Con(_, fields) if fields.is_empty() => return Some(above),
                View::Con(_, fields) => (v, above) = (fields.get(0), &above + &Int::ONE),
                _ => return Some(&self.s.tc.number(v)? + &above),
            }
            self.s.toil(1);
        }
    }

    /// `Unit` at this level.
    pub fn unit(&mut self, level: Level) -> Option<Tm> {
        let tc = &mut *self.s.tc;
        let (unit, levels) = (tc.m.record_id(tc.looks.prim()?.unit), tc.m.levels(&[level]));
        Some(tc.m.reference(Node::Record(unit, levels)))
    }

    /// `compare`, and the type of its answers.
    fn compare(&mut self) -> (Tm, Val) {
        let d = self.s.comparison();
        let (m, zero) = (&mut *self.s.tc.m, Val::nat(0));
        let (ty, at) = (m.def_type(d, self.empty.env.lv), m.run_of(&[zero; 2]));
        let answers = m.along(ty, at, false);
        (self.s.tc.def(d, &[]), self.force(answers))
    }

    /// A proof of `a ≤ b`, which holds.
    pub fn order(&mut self, a: &Int, b: &Int) -> Option<Tm> {
        let high = self.s.tc.numeral(b);
        if a.is_zero() {
            let c = self.s.tc.m.data(self.s.kit.le.0).first_con;
            return Some(self.mk(Node::Con(c, &[high])));
        }
        let (low, answers) = (self.s.tc.numeral(&(a - &Int::ONE)), self.compare().1);
        let lt = self.s.tc.m.data(DataId(self.s.tc.m.aux(answers))).first_con;
        let lt = self.mk(Node::Con(lt, &[]));
        let stays = self.mk(Node::ExtLam(lt));
        Some(
            self.s
                .kit
                .call(self.s.tc, K::CompareLt, &[low, high, stays]),
        )
    }

    /// The eliminator of `ty` at `on`, into a constant type. `method` gives the body for a constructor, under its fields and dimensions,
    /// and is handed an induction hypothesis if there is one that takes no argument.
    fn by_cases(
        &mut self,
        (cx, on, ty): (Cx, Tm, Val),
        end: End,
        method: &mut dyn FnMut(&mut Self, Cx, ConId, &[(Val, Val)], Option<Val>) -> Option<Tm>,
    ) -> Option<Tm> {
        let View::Data(d, sort, lv, args) = self.s.view(ty) else {
            return None;
        };
        let (data, m) = (self.s.tc.m.data(d), &mut *self.s.tc.m);
        let levels = [m.terms.levels(lv.levels()), &[end.level]].concat();
        let levels = m.levels(&levels);
        let (elim, params) = (m.elim_node(d, sort, levels), data.params.len());
        let (mut of, mut written) = (m.function(ty).0, Vec::new());
        for x in args.iter() {
            let pi = m.force(of);
            let dom = m.pi_dom(pi);
            written.push(quoted(m, cx, x, dom)?);
            of = m.pi_cod(pi, x);
        }
        let indices = written.split_off(params);
        for s in &data.sorts {
            written.push(m.out().lams(s.indices.len() as u32 + 1, end.ty));
        }
        for (k, con) in data.cons.iter().enumerate() {
            let (mut inner, mut fields, mut hypothesis) = (cx, Vec::<(Val, Val)>::new(), None);
            let m = &mut *self.s.tc.m;
            for (j, rec) in data.info().cons[k].recs.iter().enumerate() {
                let its = m.entry_type(ty, k as u32, j, |_, i| fields[i].0);
                let (x, h);
                (inner, x) = m.assume_so(inner, its, false);
                fields.push((x, its));
                if let Some(rec) = rec {
                    (inner, h) = m.assume_so(inner, Val::NONE, false);
                    hypothesis = hypothesis.or((rec.doms == 0).then_some(h));
                }
            }
            let terms = inner.depth - cx.depth;
            (0..con.dims).for_each(|_| inner = m.assume(inner, Val::INTERVAL).0);
            let c = ConId(data.first_con.0 + k as u32);
            let body = method(self, inner, c, &fields, hypothesis)?;
            let body = (0..con.dims).fold(body, |it, _| self.mk(Node::ExtLam(it)));
            written.push(self.s.tc.m.out().lams(terms, body));
        }
        written.extend(indices);
        written.push(on);
        Some(self.s.tc.app(elim, &written))
    }

    /// A term of `cx` that goes by the values of the subjects, each of which comes with its type.
    pub fn table(
        &mut self,
        cx: Cx,
        subjects: &[(Val, Val)],
        rows: Vec<Row>,
        end: End,
    ) -> Option<Tm> {
        self.s.descend();
        let Some(first) = rows.first().map(|it| it.1) else {
            return Some(end.otherwise);
        };
        let loose = end.loose || cx.depth > FAR;
        if rows.iter().all(|it| it.1 == first) && (loose || first == end.otherwise) {
            return Some(first);
        }
        let [(on, ty), rest @ ..] = subjects else {
            return (!end.loose).then_some(first);
        };
        let (on, ty) = (*on, self.force(*ty));
        let without =
            |rows: Vec<Row>| Vec::from_iter(rows.into_iter().map(|it| (it.0[1..].to_vec(), it.1)));
        let alike = |it: &Row| self.s.tc.m.conv(0, ty, it.0[0], rows[0].0[0]);
        if loose && is_closed(ty) && rows.iter().all(alike) {
            return self.table(cx, rest, without(rows), end);
        }
        match self.s.view(ty) {
            View::Data(d, ..) if d == self.s.kit.nat.0 => {
                let mut groups = BTreeMap::<Int, Vec<Row>>::new();
                for row in rows {
                    groups.entry(self.numeral(row.0[0])?).or_default().push(row);
                }
                let mut leaves = Vec::new();
                for (n, rows) in groups {
                    leaves.push((n, self.table(cx, rest, without(rows), end)?));
                }
                let on = quoted(self.s.tc.m, cx, on, Val::NONE)?;
                self.by_halves(cx, on, &leaves, end)
            }
            View::Data(d, ..) if self.s.tc.m.data(d).cons.iter().all(|c| c.dims == 0) => {
                let mut opened = Vec::new();
                for (values, t) in rows {
                    let head = self.force(values[0]);
                    let (c, fields) = self.s.tc.m.as_con(head)?;
                    opened.push((c, ([&fields.to_vec(), &values[1..]].concat(), t)));
                }
                let on = quoted(self.s.tc.m, cx, on, Val::NONE)?;
                self.by_cases((cx, on, ty), end, &mut |it, inner, c, fields, _| {
                    let its = (opened.iter().filter(|row| row.0 == c)).map(|row| row.1.clone());
                    it.table(inner, &[fields, rest].concat(), its.collect(), end)
                })
            }
            View::Record(..) | View::RecTy(..) => {
                let m = &mut *self.s.tc.m;
                let labels = m.terms.labels(m.labels(ty));
                let field = |(k, &l)| (m.proj(on, l), m.field_type(ty, on, k));
                let fields = Vec::from_iter(labels.iter().enumerate().map(field));
                let opened = rows.into_iter().map(|(values, t)| {
                    let own = labels.iter().map(|&l| m.proj(values[0], l));
                    (own.chain(values[1..].iter().copied()).collect(), t)
                });
                let opened = opened.collect();
                self.table(cx, &[&fields, rest].concat(), opened, end)
            }
            _ => self.table(cx, rest, without(rows), end),
        }
    }

    /// A search tree over ascending numerals.
    fn by_halves(&mut self, cx: Cx, on: Tm, leaves: &[(Int, Tm)], end: End) -> Option<Tm> {
        self.s.descend();
        if leaves.is_empty() {
            return Some(end.otherwise);
        }
        let (half, (compare, answers)) = (leaves.len() / 2, self.compare());
        let below = self.by_halves(cx, on, &leaves[..half], end)?;
        let above = self.by_halves(cx, on, &leaves[half + 1..], end)?;
        let at = self.s.tc.numeral(&leaves[half].0);
        let mut each = [below, leaves[half].1, above].into_iter();
        let answer = self.s.tc.app(compare, &[on, at]);
        self.by_cases((cx, answer, answers), end, &mut |_, _, _, _, _| each.next())
    }

    /// From `no`, of an empty type, a term of `into`; all are of `cx`.
    pub fn absurd(&mut self, cx: Cx, (no, empty): (Tm, Val), into: Val) -> Option<Tm> {
        let m = &mut *self.s.tc.m;
        let level = m.sort_of(cx.depth, into).level().ok()?;
        let ty = quoted(m, cx, into, Val::NONE)?;
        let ty = m.shift(ty, 1);
        let end = End {
            ty,
            level,
            otherwise: ty,
            loose: false,
        };
        self.by_cases((cx, no, empty), end, &mut |_, _, _, _, _| None)
    }

    /// ⊥ from `it`, a term of `cx` whose type `ty` is closed. Functions are taken at the values of `binders`, as far as these go.
    pub fn against(&mut self, cx: Cx, it: Tm, ty: Val, binders: &[V]) -> Option<Tm> {
        self.s.descend();
        self.has_steps()?;
        let ty = self.force(ty);
        is_closed(ty).then_some(())?;
        let at_once = match self.s.view(ty) {
            View::Data(d, ..) if d == self.s.kit.bottom.0 => return Some(it),
            View::Data(d, _, _, args) if d == self.s.kit.le.0 => {
                let (a, b) = (self.numeral(args.get(0))?, self.numeral(args.get(1))?);
                return (a > b).then(|| self.no_order(a, b, it));
            }
            View::Data(d, ..) if self.s.tc.m.indices(ty).is_empty() => {
                let (no, level) = (self.s.kit.bottom.1, self.s.tc.m.level_nat(0));
                let end = End {
                    ty: no,
                    level,
                    otherwise: no,
                    loose: false,
                };
                // (any two elements of ⊥ are equal, so the boundary of a path holds)
                let no = self.by_cases(
                    (cx, it, ty),
                    end,
                    &mut |it, inner, c, fields, hypothesis| {
                        if let Some(h) = hypothesis {
                            return quoted(it.s.tc.m, inner, h, Val::NONE);
                        }
                        let plain = fields.iter().zip(&it.s.tc.m.con_of(c).3.recs);
                        (plain.filter(|it| it.1.is_none())).find_map(|(&(x, its), _)| {
                            let x = quoted(it.s.tc.m, inner, x, Val::NONE)?;
                            it.against(inner, x, its, &[])
                        })
                    },
                );
                // (only where a field names another can a proof of the denial do better)
                let info = self.s.tc.m.data(d).info();
                if no.is_some() || !info.cons.iter().any(|c| c.dependent.contains(&true)) {
                    return no;
                }
                None
            }
            View::Pi(..) => {
                let dom = self.s.tc.m.pi_dom(ty);
                let (x, rest) = match binders {
                    [first, rest @ ..] => (self.of_a_binder(*first, dom)?, rest),
                    [] => (self.value(dom, Hint::Nth(0))?, binders),
                };
                let (applied, value) = (self.s.tc.app(it, &[x]), self.eval(x));
                let cod = self.s.tc.m.pi_cod(ty, value);
                return self.against(cx, applied, cod, rest);
            }
            View::Record(..) | View::RecTy(..) => {
                let m = &mut *self.s.tc.m;
                let (labels, whole) = (m.terms.labels(m.labels(ty)), m.eval_in(cx.env, it));
                let mut all_told = true;
                for (k, &label) in labels.iter().enumerate() {
                    let its = self.s.tc.m.field_type(ty, whole, k);
                    let (its, field) = (self.force(its), self.mk(Node::Proj(it, label)));
                    all_told &= is_closed(its);
                    if let no @ Some(_) = self.against(cx, field, its, binders) {
                        return no;
                    }
                }
                (!all_told).then_some(None)?
            }
            View::Ext(..) => {
                let [of, a, b] = self.s.path_of(ty)?;
                let (path, i) = (self.s.tc.m.shift(it, 1), self.mk(Node::Var(0)));
                let along = self.mk(Node::ExtApp(path, &[i]));
                return self.apart(cx, along, [of, a, b], binders);
            }
            _ => None,
        };
        at_once.or_else(|| {
            let from = quoted(self.s.tc.m, self.empty, ty, Val::NONE)?;
            let no = self.s.kit.bottom.1;
            let denial = self.mk(Node::Pi(from, no));
            let goal = self.eval(denial);
            let no = self.proved(goal)?;
            let no = self.mk(Node::The(denial, no));
            Some(self.s.tc.app(no, &[it]))
        })
    }

    fn no_order(&mut self, a: Int, b: Int, it: Tm) -> Tm {
        let mut exs = Exs::default();
        let [a, b] = [a, b].map(|n| exs.mk(write::Node::Num(n)));
        let no = added_up(self.s.tc, &mut self.s.kit, &exs, &[(false, a, b, 1)]).term;
        self.s.tc.app(no, &[it])
    }

    /// ⊥ from a line from `a` to `b` in `of`, a term under `cx` and a dimension.
    fn apart(&mut self, cx: Cx, along: Tm, [of, a, b]: [Val; 3], binders: &[V]) -> Option<Tm> {
        self.s.descend();
        let of = self.force(of);
        let [zero, one] = [Node::Zero, Node::One].map(|r| self.mk(r));
        match self.s.view(of) {
            View::Pi(..) => {
                let dom = self.s.tc.term_pi(of)?.0;
                let at = binders.first().and_then(|&x| self.of_a_binder(x, dom));
                let x = at.or_else(|| self.value(dom, Hint::Nth(0)))?;
                let value = self.eval(x);
                let m = &mut *self.s.tc.m;
                let ends = [m.pi_cod(of, value), m.app(a, value), m.app(b, value)];
                let along = self.s.tc.app(along, &[x]);
                let rest = binders.get(1..).unwrap_or_default();
                self.apart(cx, along, ends, rest)
            }
            View::Type(_) => {
                ([(zero, one, a, b), (one, zero, b, a)].into_iter()).find_map(|(r, s, from, to)| {
                    let x = self.value(from, Hint::Nth(0))?;
                    let moved = self.mk(Node::Coe([r, s, along, x]));
                    self.against(cx, moved, to, &[])
                })
            }
            _ => {
                let level = self.s.tc.m.level_nat(0);
                let yes = self.unit(level)?;
                let no = self.s.kit.bottom.1;
                let ty = self.mk(Node::Type(level));
                let m = &mut *self.s.tc.m;
                let end = End {
                    ty,
                    level: m.level_succ(level),
                    otherwise: no,
                    loose: true,
                };
                let ((inner, x), dom) = (
                    m.assume_so(self.empty, of, false),
                    quoted(m, self.empty, of, Val::NONE)?,
                );
                let tells =
                    self.table(inner, &[(x, of)], vec![(vec![a], yes), (vec![b], no)], end)?;
                let tells = self.mk(Node::Lam(Binder::Term, tells));
                let typed = self.mk(Node::Pi(dom, ty));
                let tells = self.mk(Node::The(typed, tells));
                let line = self.s.tc.app(tells, &[along]);
                let none = self.s.tc.m.out().labels(&[]);
                let tt = self.mk(Node::Rec(none, &[]));
                Some(self.mk(Node::Coe([zero, one, line, tt])))
            }
        }
    }

    /// The constructor at values for its fields, if it builds this type: those that the indices tell, else those that the hints give.
    pub fn constructed(&mut self, ty: Val, c: ConId, hint: &dyn Fn(usize) -> Hint) -> Option<Tm> {
        let (View::Data(_, _, lv, _), (_, _, con, info)) = (self.s.view(ty), self.s.tc.m.con_of(c))
        else {
            return None;
        };
        let at = self.s.tc.m.con_ref(c).at;
        let (params, indices) = (self.s.tc.m.params(ty), self.s.tc.m.indices(ty));
        let scope = self.s.tc.m.push_all(Scope::empty(lv), params.iter());
        let (mut told, mut open) = (vec![None; con.fields.len()], Vec::new());
        if !indices.is_empty() {
            for k in 0..told.len() {
                let its = self.s.tc.m.entry_type(ty, at, k, |_, j| open[j]);
                open.push(self.s.tc.rigid(its).1);
            }
            let target = (info.target.iter()).map(|&t| self.s.tc.m.eval_with(scope, &open, t));
            let mut work = Vec::from_iter(target.zip(indices.iter()));
            while let Some((p, v)) = work.pop() {
                let (p, v) = (self.force(p), self.force(v));
                if let Some(k) = open.iter().position(|&x| x == p) {
                    told[k] = Some(v);
                } else if let (Some(p), Some(v)) = (self.s.tc.m.as_con(p), self.s.tc.m.as_con(v)) {
                    (p.0 == v.0).then_some(())?;
                    work.extend(p.1.iter().zip(v.1.iter()).filter(|it| !is_closed(it.0)));
                }
            }
        }
        let (mut terms, mut values) = (Vec::new(), Vec::new());
        for (k, told) in told.into_iter().enumerate() {
            let its = self.s.tc.m.entry_type(ty, at, k, |_, j| values[j]);
            let t = match told {
                Some(v) if self.s.tc.is_of(self.empty, v, its) => {
                    quoted(self.s.tc.m, self.empty, v, its)?
                }
                Some(_) => return None,
                None => self.value(its, hint(k))?,
            };
            terms.push(t);
            values.push(self.eval(t));
        }
        let (m, made) = (&mut *self.s.tc.m, info.target.iter());
        let made = Vec::from_iter(made.map(|&t| m.eval_with(scope, &values, t)));
        let whole = m.like(ty, m.parts(ty).to(2 + params.len()).iter().chain(made));
        (indices.is_empty() || m.conv_ty(0, whole, ty)).then(|| self.mk(Node::Con(c, &terms)))
    }

    /// A record of this type, field by field.
    pub fn fields(
        &mut self,
        ty: Val,
        hint: &mut dyn FnMut(&mut Self, usize) -> Hint,
    ) -> Option<Tm> {
        let (mut terms, mut values) = (Vec::new(), Vec::new());
        for k in 0..self.s.tc.m.tele(ty, FIELDS).len() {
            let its = self.s.tc.m.entry_type(ty, FIELDS, k, |_, j| values[j]);
            let hint = hint(self, k);
            terms.push(self.value(its, hint)?);
            values.push(self.eval(terms[k]));
        }
        let labels = self.s.tc.m.labels(ty);
        Some(self.mk(Node::Rec(labels, &terms)))
    }
}
