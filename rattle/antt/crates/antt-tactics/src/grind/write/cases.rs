// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Eliminators: for splits, for empty types, and for functions by cases.

use super::{PATH, Slot, Typed, Writer, untold};
use crate::grind::proof::Cases;
use crate::grind::told::Outside;
use crate::grind::{Stop, Try};
use antt_values::data::{ConInfo, RecInfo};
use antt_values::{Level, Name, Node, Sort, Tm, Val, View};

/// The method of a constructor, by its place in the declaration and what is derived from it; none, if it is of another sort.
type Method<'f> = dyn Fn(&mut Writer, u32, &ConInfo) -> Option<Tm> + 'f;

/// How many variables a method binds: the fields, and a hypothesis after each that recurs.
pub(super) fn binders(fields: &[Option<RecInfo>]) -> u32 {
    (fields.len() + fields.iter().flatten().count()) as u32
}

impl Writer<'_, '_, '_, '_> {
    /// A depth above all variables that the search has bound.
    pub(super) fn depth(&self) -> u32 {
        self.base.max(self.s.proofs.deepest)
    }

    /// The level of a type.
    pub(super) fn level_of(&mut self, ty: Val) -> Try<Level> {
        match self.s.tc.m.sort_of(self.depth(), ty) {
            Sort::Kan(l) => Ok(l),
            _ => Err(untold()),
        }
    }

    /// The eliminator of `ty` at `on`, into a constant type. Its methods are closed, and written once for each `which`.
    pub(super) fn by_cases(
        &mut self,
        (ty, on): (Val, Tm),
        (into, level): (Tm, Level),
        which: (u32, usize),
        each: &Method,
    ) -> Try<Tm> {
        let ty = self.s.force(ty);
        let known = self.functions.get(&(ty, into, which)).copied();
        let cases = known.map_or_else(
            || self.eliminator(ty, (&|_, _| Ok(into), into, level), each),
            Ok,
        )?;
        self.functions.insert((ty, into, which), cases);
        self.taken_apart(ty, cases, on)
    }

    fn taken_apart(&mut self, ty: Val, cases: Tm, on: Tm) -> Try<Tm> {
        let (params, indices) = (self.s.tc.m.params(ty), self.s.tc.m.indices(ty));
        let mut args = self.typed_by(ty, indices.to_vec(), params.len())?;
        args.push(on);
        Ok(self.app(cases, &args))
    }

    /// The eliminator at its parameters, motives and methods. `motive` is asked at the indices and the element. Another sort has the
    /// motive `other → other` if `each` gives nothing for one of its constructors, else `other`.
    fn eliminator(
        &mut self,
        ty: Val,
        (motive, other, level): (&dyn Fn(&mut Self, &[Tm]) -> Try<Tm>, Tm, Level),
        each: &Method,
    ) -> Try<Tm> {
        let View::Data(d, sort, ..) = self.s.view(ty) else {
            return Err(untold());
        };
        let m = &mut *self.s.tc.m;
        let (data, levels, params) = (m.data(d), m.levels_at(ty), m.params(ty));
        if data.cons.iter().any(|c| c.dims > 0) {
            return Err(Stop::Outside(Outside::DataType));
        }
        let levels = m.levels(&[m.terms.levels(levels), &[level]].concat());
        let head = m.elim_node(d, sort, levels);
        let (mut methods, last) = (Vec::new(), m.out().var(0));
        for (k, (con, info)) in (0..).zip(data.cons.iter().zip(&data.info().cons)) {
            let own = each(self, k, info);
            let same = |w: &mut Self| w.s.tc.m.out().lams(binders(&info.recs) + 1, last);
            methods.push((con.sort, own.is_none(), own.unwrap_or_else(|| same(self))));
        }
        let mut args = self.typed_by(ty, params.to_vec(), 0)?;
        for (s, it) in (0..).zip(&data.sorts) {
            let over =
                Vec::from_iter((0..=it.indices.len()).map(|_| self.a_slot(Slot::Bound, Name(0))));
            let end = match s == sort {
                true => motive(self, &over)?,
                false if methods.iter().any(|it| it.0 == s && it.1) => self.arrow(other, other),
                false => other,
            };
            args.push(over.iter().rev().fold(end, |t, &x| self.lam(Some(x), t)));
        }
        args.extend(methods.iter().map(|it| it.2));
        Ok(self.app(head, &args))
    }

    /// Arguments of a type's former, from position `first` on.
    fn typed_by(&mut self, ty: Val, all: Vec<Val>, first: usize) -> Try<Vec<Tm>> {
        let one = |(k, v)| {
            self.value(v, Val::NONE).or_else(|_| {
                let (former, args) = self.s.tc.m.function(ty);
                let of = self.s.tc.m.along(former, args.to(k), true);
                self.value(v, of)
            })
        };
        (first..).zip(all).map(one).collect()
    }

    /// The equations that a case knows of the indices and the element stand in the motive, if some case names them.
    pub(super) fn cases(&mut self, it: &Cases) -> Try<Tm> {
        let on = self.row(it.on)?;
        let goal = self.value(it.goal, Val::NONE)?;
        let ty = self.s.force(it.ty);
        let View::Data(d, sort, ..) = self.s.view(ty) else {
            return Err(untold());
        };
        let (mut level, indices) = (self.level_of(it.goal)?, self.s.tc.m.indices(ty));
        let (mut bodies, mut known) = (Vec::new(), vec![false; indices.len() + 1]);
        for case in &it.each {
            let fields = case
                .fields
                .iter()
                .map(|&x| self.variable(x))
                .collect::<Try<Vec<_>>>()?;
            let (body, mut told) = (self.row(case.body)?, vec![None; known.len()]);
            let is = case.is.iter().map(|&x| (indices.len(), x));
            for (k, x) in case.indices.iter().copied().enumerate().chain(is) {
                told[k] = Some(self.variable(x)?).filter(|&x| self.names(body, x));
                known[k] |= told[k].is_some();
            }
            bodies.push((fields, told, body));
        }
        // (each with its place, its type and its start)
        let mut paths = Vec::new();
        let written = self.typed_by(ty, indices.to_vec(), self.s.tc.m.params(ty).len())?;
        for k in (0..known.len()).filter(|&k| known[k]) {
            let earlier = |_: &mut _, j| indices.get(j);
            let of = match written.get(k) {
                Some(_) => (self.s.tc.m).entry_type(ty, antt_values::cube::INDICES, k, earlier),
                None => it.ty,
            };
            let its = self.level_of(of)?;
            level = self.s.tc.m.level_max(level, its);
            paths.push((
                k,
                self.value(of, Val::NONE)?,
                written.get(k).copied().unwrap_or(on),
            ));
        }
        let motive = |w: &mut Self, at: &[Tm]| {
            (paths.iter().rev()).try_fold(goal, |t, &(k, of, from)| {
                let path = w.path_type(of, from, at[k]);
                Ok(w.arrow(path, t))
            })
        };
        let other = motive(self, &[&written[..], &[on]].concat())?;
        let mut methods = Vec::new();
        for (_, told, body) in &bodies {
            let body = self.here(*body, Typed::Of(it.goal));
            methods.push((paths.iter().rev()).fold(body, |t, it| self.lam(told[it.0], t)));
        }
        let own = (0..)
            .zip(&self.s.tc.m.data(d).cons)
            .filter(|it| it.1.sort == sort);
        let own = Vec::from_iter(own.map(|it| it.0));
        let place = |k| own.iter().position(|&it| it == k);
        let each = |w: &mut Writer, k, info: &ConInfo| {
            let at = place(k)?;
            let over = |t, (j, rec): (usize, &Option<_>)| {
                let t = if rec.is_some() { w.lam(None, t) } else { t };
                w.lam(bodies[at].0.get(j).copied(), t)
            };
            Some((info.recs.iter().enumerate().rev()).fold(methods[at], over))
        };
        let whole = self.eliminator(ty, (&motive, other, level), &each)?;
        let whole = self.taken_apart(ty, whole, on)?;
        let stays = |w: &mut Self, t| {
            let t = w.under(None, t);
            w.mk(Node::ExtLam(t))
        };
        let stay = Vec::from_iter(paths.iter().map(|it| stays(self, it.2)));
        Ok(self.app(whole, &stay))
    }

    pub(super) fn path_type(&mut self, of: Tm, from: Tm, to: Tm) -> Tm {
        self.marked(PATH, &[of, from, to])
    }

    /// The universe in which the type lies.
    pub(super) fn universe_of(&mut self, ty: Val) -> Try<Tm> {
        let head = self.s.force(ty);
        match self.s.view(head) {
            View::Con(..) | View::Rec(..) | View::Lam(..) | View::Function | View::ExtLam(_) => {
                Err(untold())
            }
            _ => self.level_of(ty).map(|l| self.mk(Node::Type(l))),
        }
    }
}
