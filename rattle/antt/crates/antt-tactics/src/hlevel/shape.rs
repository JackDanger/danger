// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A record as nested pairs, and a data type as the sum of its constructors' fields: the rules that a goal's own shape gives.

use super::leads::DECIDED;
use super::{ALWAYS, EMPTY, LEVELS};
use crate::added::*;
use crate::search::fit::Shaped;
use crate::tc::Tc;
use antt_tree::ids;
use antt_values::globals::{Data, Extension};
use antt_values::{
    Binder, ConId, Cx, DataId, Labels, Lenv, Level, Name, Node, Scope, Sort, Tm, Val, View,
};

/// A data type of two type parameters and two constructors, each with one field of one parameter's type; the constructors' places, by parameter.
pub type Sum = (DataId, [u32; 2]);
type Case = (ConId, Vec<(Name, Tm)>);

#[derive(Default)]
pub struct Cases {
    /// the data types at which a rule on retracts has been tried
    pub met: Vec<DataId>,
    /// the sums of which a listed lemma speaks; `None` until the call has failed without them
    pub sums: Option<Vec<Sum>>,
    /// it has been asked of a data type that it is a set
    pub a_set: bool,
    /// of the data type that was last seen as a sum: whether it is itself one of `sums`, and whether one of them was used
    pub last: (bool, bool),
    /// a record has been seen in halves
    pub halved: bool,
    /// records are to be seen as a row of pairs
    pub in_a_row: bool,
    /// the call's goal ends in a level
    pub a_level: bool,
}

/// One type, with no index, no recursion and no path constructor.
pub fn goes_by_cases(it: &Data) -> bool {
    it.sorts.len() == 1
        && it.info().plain
        && it
            .info()
            .cons
            .iter()
            .all(|c| c.recs.iter().all(Option::is_none))
}

/// The parts of `whole`, which is `n` parts in even halves.
fn parts_of_the_halves<T: Copy>(whole: T, n: usize, half: &mut dyn FnMut(T, usize) -> T) -> Vec<T> {
    let (mut parts, mut left) = (Vec::new(), vec![(whole, n)]);
    while let Some((it, n)) = left.pop() {
        match n {
            1 => parts.push(it),
            _ => left.extend([(half(it, 1), n - n / 2), (half(it, 0), n / 2)]),
        }
    }
    parts
}

/// A type as sums and pairs.
pub trait Shapes {
    fn a_sum(&mut self, d: DataId) -> Option<Sum>;
    fn of_levels(&mut self, which: usize, levels: &[Level]) -> Option<Tm>;
    fn kan(&mut self, cx: Cx, ty: Tm) -> Option<Level>;
    fn pair(&mut self) -> (Labels, [Name; 2]);
    fn lam(&mut self, body: Tm) -> Tm;
    fn index(&mut self, x: usize) -> Tm;
    fn nested(&mut self, parts: &[Tm], types: bool) -> Option<Tm>;
    fn parts_of_the_pairs(&mut self, n: usize) -> Vec<Tm>;
    fn halved(
        &mut self,
        cx: Cx,
        _: (Scope, &[Tm], &[Name]),
        earlier: Vec<Val>,
        n: usize,
    ) -> (Tm, Tm);
    fn summed(
        &mut self,
        cx: Cx,
        _: (Tm, Level),
        cons: &[Case],
        sum: Option<Sum>,
    ) -> Option<(Tm, Level, Tm, Vec<Tm>)>;
    fn as_a_sum(&mut self, cx: Cx, ty: Val, cases: &mut Cases, way: usize) -> Option<[Tm; 4]>;
    fn as_pairs(
        &mut self,
        cx: Cx,
        ty: Val,
        cases: &mut Cases,
        way: Option<usize>,
    ) -> Option<Option<[Tm; 4]>>;
    fn by_its_shape(
        &mut self,
        cx: Cx,
        goal: Val,
        cases: &mut Cases,
        way: Option<usize>,
    ) -> Option<Shaped>;
}

/// The arguments of a data type in head form, each at its type. (The type's own term may be the name of a `let`.)
fn arguments_of(tc: &mut Tc, cx: Cx, data: Val) -> Vec<Tm> {
    let (former, args) = tc.m.function(data);
    let each = |(k, it)| {
        let ty = tc.m.along(former, args.to(k), true);
        tc.m.quote_at(cx, it, ty)
    };
    args.iter().enumerate().map(each).collect()
}

impl<'h> Shapes for Tc<'_, 'h> {
    fn a_sum(&mut self, d: DataId) -> Option<Sum> {
        let (it, terms) = (self.m.data(d), self.m.terms);
        (goes_by_cases(it) && it.params.len() == 2 && it.cons.len() == 2).then_some(())?;
        let takes = |param: u32| {
            (0..2).find(|&n| matches!(it.info().cons[n as usize].fields[..], [one] if terms.var(one) == Some(1 - param)))
        };
        Some((d, [takes(0)?, takes(1)?]))
    }

    fn of_levels(&mut self, which: usize, levels: &[Level]) -> Option<Tm> {
        let d = self.built_in(&format!("Prim.Derive.{}", LEVELS[which]))?;
        Some(self.def(d, levels))
    }

    fn kan(&mut self, cx: Cx, ty: Tm) -> Option<Level> {
        if let Ok(Sort::Kan(l)) = self.sort(cx, ty) {
            Some(l)
        } else {
            None
        }
    }

    fn pair(&mut self) -> (Labels, [Name; 2]) {
        let names = ["0", "1"].map(|it| self.m.name(it));
        (self.m.out().labels(&names), names)
    }

    fn lam(&mut self, body: Tm) -> Tm {
        let x = self.m.name("x");
        self.m.out().lam(x, Binder::Term, body)
    }

    fn index(&mut self, x: usize) -> Tm {
        self.m.out().var(x as u32)
    }

    /// As nested pairs, of types or of terms.
    fn nested(&mut self, parts: &[Tm], types: bool) -> Option<Tm> {
        let labels = self.pair().0;
        parts.iter().copied().rev().reduce(|rest, part| {
            let both = [part, rest];
            self.mk(if types {
                Node::RecTy(labels, &both)
            } else {
                Node::Rec(labels, &both)
            })
        })
    }

    /// The parts of the innermost variable, which is nested pairs.
    fn parts_of_the_pairs(&mut self, n: usize) -> Vec<Tm> {
        let ([first, second], mut rest) = (self.pair().1, self.index(0));
        let part = |j| {
            let here = rest;
            rest = self.mk(Node::Proj(here, second));
            if j + 1 == n {
                here
            } else {
                self.mk(Node::Proj(here, first))
            }
        };
        (0..n).map(part).collect()
    }

    /// The next `n` fields as pairs in even halves: the type, and the tuple of the innermost variable's fields.
    fn halved(
        &mut self,
        cx: Cx,
        tele @ (at, fields, names): (Scope, &[Tm], &[Name]),
        mut earlier: Vec<Val>,
        n: usize,
    ) -> (Tm, Tm) {
        self.m.meter.probe();
        if n == 1 {
            let (ty, x) = (
                self.m.eval_with(at, &earlier, fields[earlier.len()]),
                self.index(0),
            );
            return (
                self.m.quote(cx, ty),
                self.mk(Node::Proj(x, names[earlier.len()])),
            );
        }
        let ((labels, halves), first) =
            (self.pair(), self.halved(cx, tele, earlier.clone(), n / 2));
        let of = self.m.eval_in(cx.env, first.0);
        let (under, x) = self.m.assume(cx, of);
        earlier.extend(parts_of_the_halves(x, n / 2, &mut |v, j| {
            self.m.proj(v, halves[j])
        }));
        let second = self.halved(under, tele, earlier, n - n / 2);
        (
            self.mk(Node::RecTy(labels, &[first.0, second.0])),
            self.mk(Node::Rec(labels, &[first.1, second.1])),
        )
    }

    /// The constructors as one type, in even halves: that type, its level, the function from it to `data`, and for each constructor, under its fields, its element.
    fn summed(
        &mut self,
        cx: Cx,
        (data, level): (Tm, Level),
        cons: &[Case],
        sum: Option<Sum>,
    ) -> Option<(Tm, Level, Tm, Vec<Tm>)> {
        self.m.meter.probe();
        let motive = self.m.shift(data, 1);
        let motive = self.lam(motive);
        let (ty, from, methods) = match cons {
            [] => {
                let lemma = self.of_levels(EMPTY, &[])?;
                let says = self.m.type_of_reference(lemma)?;
                let empty = *self.m.terms.app(says)?.1.last()?;
                let Node::Data(d, sort, _) = self.m.node(empty) else {
                    return None;
                };
                let levels = self.m.levels(&[level]);
                let elim = self.m.elim_node(d, sort, levels);
                (empty, self.app(elim, &[motive]), Vec::new())
            }
            [(con, fields)] => {
                let (unit, levels) = (
                    self.m.record_id(self.looks.prim()?.unit),
                    self.m.levels(&[level]),
                );
                let ty = self
                    .nested(&Vec::from_iter(fields.iter().map(|f| f.1)), true)
                    .unwrap_or_else(|| self.m.reference(Node::Record(unit, levels)));
                let (parts, vars) = (
                    self.parts_of_the_pairs(fields.len()),
                    Vec::from_iter((0..fields.len()).rev().map(|x| self.index(x))),
                );
                let (made, none) = (self.mk(Node::Con(*con, &parts)), self.m.out().labels(&[]));
                let tuple = self
                    .nested(&vars, false)
                    .unwrap_or_else(|| self.mk(Node::Rec(none, &[])));
                (ty, self.lam(made), vec![tuple])
            }
            _ => {
                let ((d, sides), (left, right)) = (sum?, cons.split_at(cons.len() / 2));
                let (left, right) = (
                    self.summed(cx, (data, level), left, sum)?,
                    self.summed(cx, (data, level), right, sum)?,
                );
                let (it, terms, zero) = (self.m.data(d), self.m.terms, self.m.level_nat(0));
                let side = |p| {
                    (0..2).find(|&side| matches!(terms.node(it.params[side]), Node::Type(l) if terms.atom(l) == Some((p, 0))))
                };
                let mut levels = Vec::from_iter(
                    (0..it.levels).map(|p| side(p).map_or(zero, |side| [left.1, right.1][side])),
                );
                let own = self.m.levels(&levels);
                levels.push(level);
                let (former, all) = (
                    self.m.reference(Node::Data(d, 0, own)),
                    self.m.levels(&levels),
                );
                let (elim, method) = (self.m.elim_node(d, 0, all), |con: u32| {
                    [left.2, right.2][usize::from(sides[1] == con)]
                });
                let (ty, from) = (
                    self.app(former, &[left.0, right.0]),
                    self.app(elim, &[left.0, right.0, motive, method(0), method(1)]),
                );
                let bodies = sides
                    .into_iter()
                    .zip([left.3, right.3])
                    .flat_map(|(con, all)| all.into_iter().map(move |body| (con, body)));
                (
                    ty,
                    from,
                    bodies
                        .map(|(con, body)| self.mk(Node::Con(ConId(it.first_con.0 + con), &[body])))
                        .collect(),
                )
            }
        };
        Some((ty, self.kan(cx, ty)?, from, methods))
    }

    /// The data type `ty`, in head form, as the sum of its constructors' fields by the sum numbered `way`.
    fn as_a_sum(&mut self, cx: Cx, ty: Val, cases: &mut Cases, way: usize) -> Option<[Tm; 4]> {
        let View::Data(d, _, lv, args) = self.m.view(ty) else {
            return None;
        };
        let (sums, it) = (
            cases.sums.as_ref()?,
            Some(self.m.data(d)).filter(|it| goes_by_cases(it))?,
        );
        let (takes_one, sum) = (
            it.cons.len() > 1,
            sums.get(way).copied().filter(|it| it.0 != d),
        );
        (if takes_one { sum.is_some() } else { way == 0 }).then_some(())?;
        cases.last = (sums.iter().any(|it| it.0 == d), takes_one);
        let (data, at) = (
            self.m.quote(cx, ty),
            self.m.push_all(Scope::empty(lv), args.iter()),
        );
        let (params, level, levels) = (
            arguments_of(self, cx, ty),
            self.kan(cx, data)?,
            self.m.levels_at(ty),
        );
        let case = |k: usize| {
            (
                ConId(it.first_con.0 + k as u32),
                self.telescope(cx, at, &it.info().cons[k].fields, &it.cons[k].names)
                    .1,
            )
        };
        let cons = Vec::from_iter((0..it.cons.len()).map(case));
        let (summed, its_level, from, bodies) = self.summed(cx, (data, level), &cons, sum)?;
        (summed != data).then_some(())?;
        let by_cases = |tc: &mut Self, above: u32, level: Level, motive: Tm, bodies: &[Tm]| {
            let mut args = Vec::from_iter(params.iter().map(|&it| tc.m.shift(it, above)));
            args.push(motive);
            args.extend(cons.iter().zip(bodies).map(|(con, &body)| {
                con.1
                    .iter()
                    .rev()
                    .fold(body, |body, f| tc.m.out().lam(f.0, Binder::Term, body))
            }));
            let all = tc.m.levels(&[tc.m.terms.levels(levels), &[level]].concat());
            let elim = tc.m.elim_node(d, 0, all);
            tc.app(elim, &args)
        };
        // by a call with a name, so that the sum is not computed again for each case
        let (above, universe) = (self.m.level_succ(its_level), self.mk(Node::Type(its_level)));
        let always = self.of_levels(ALWAYS, &[level, above])?;
        let constant = self.app(always, &[data, universe, summed]);
        let to = by_cases(self, 0, its_level, constant, &bodies);
        // the path stands under the two functions and the element
        let [x, hither, forth] = [0, 1, 2].map(|x| self.index(x));
        let (there, family) = (self.app(forth, &[x]), self.m.shift(data, 4));
        let start = self.app(hither, &[there]);
        let path = self.path_type(family, start, x);
        let stays = |(con, fields): &Case| {
            let vars = Vec::from_iter((1..=fields.len()).rev().map(|x| self.index(x)));
            let made = self.mk(Node::Con(*con, &vars));
            self.path(made)
        };
        let (stays, motive) = (Vec::from_iter(cons.iter().map(stays)), self.lam(path));
        Some([summed, to, from, by_cases(self, 2, level, motive, &stays)])
    }

    /// Of a record type that is no plain pair and hides no field: its fields as pairs, the function to them, the one back, and, under a binder for each, the
    /// proof that there and back is the identity. `Some(None)`: it has no field. A data type is seen as a sum if there is a `way`, and else noted.
    fn as_pairs(
        &mut self,
        cx: Cx,
        ty: Val,
        cases: &mut Cases,
        way: Option<usize>,
    ) -> Option<Option<[Tm; 4]>> {
        let head = self.m.force(ty);
        if let View::Data(d, ..) = self.m.view(head) {
            cases.met.extend(way.is_none().then_some(d));
            return self.as_a_sum(cx, head, cases, way?).map(Some);
        }
        let (at, fields, labels) = self.m.record_fields(head).filter(|_| way.is_none())?;
        let (names, n, (pair, halves)) = (self.m.terms.labels(labels), fields.len(), self.pair());
        match self.m.view(head) {
            View::Record(r, ..) => (0..n as u32)
                .all(|k| !self.field_hidden(r, k))
                .then_some(())?,
            _ => (labels != pair).then_some(())?,
        }
        let x = self.index(0);
        let (pairs, to, parts) = if n > 3 && !cases.in_a_row {
            cases.halved = true;
            let (pairs, to) = self.halved(cx, (at, fields, names), Vec::new(), n);
            (
                pairs,
                to,
                parts_of_the_halves(x, n, &mut |t, j| self.mk(Node::Proj(t, halves[j]))),
            )
        } else {
            let types = Vec::from_iter(
                self.telescope(cx, at, fields, names)
                    .1
                    .into_iter()
                    .map(|it| it.1),
            );
            let Some(pairs) = self.nested(&types, true) else {
                return Some(None);
            };
            let all = Vec::from_iter(names.iter().map(|&f| self.mk(Node::Proj(x, f))));
            (pairs, self.nested(&all, false)?, self.parts_of_the_pairs(n))
        };
        let element = self.index(1);
        let [to, from, back] =
            [to, self.mk(Node::Rec(labels, &parts)), self.path(element)].map(|body| self.lam(body));
        Some(Some([pairs, to, from, back]))
    }

    /// If the goal says a level: a function from a proof of the same statement about what its type is made of.
    #[expect(
        clippy::disallowed_methods,
        reason = "bindings are in the key of the session"
    )]
    fn by_its_shape(
        &mut self,
        cx: Cx,
        goal: Val,
        cases: &mut Cases,
        way: Option<usize>,
    ) -> Option<Shaped> {
        let (ty, level) = self.level_of(cx, goal)?;
        let (decided, head) = (level == DECIDED, self.m.force(ty));
        let ends = if decided { 2 } else { 2 * level as usize };
        if level > 1
            && let View::Data(d, sort, ..) = self.m.view(head)
        {
            cases.met.extend(way.is_none().then_some(d));
            cases.a_set = true;
            way.filter(|it| *it == 0)?;
            let literals = [Extension::Nat, Extension::Char, Extension::String]
                .iter()
                .any(|&x| self.m.literal_sort(x) == Some(d));
            let derived = self.looks.derived(ids::Sort {
                data: self.m.outer_id(d.0).1,
                sort,
            });
            let wanted = self.m.data(d).cons.iter().all(|c| c.dims == 0);
            if derived.is_none() && wanted {
                self.underived.get_or_insert((d, sort));
            }
            let derived = derived?;
            let by = if decided {
                derived.discrete.filter(|_| !literals)
            } else {
                derived.is_set
            }?;
            cases.last = (false, false);
            let (args, levels, by) = (
                arguments_of(self, cx, head),
                self.m.levels_at(head),
                self.m.def_id(by),
            );
            let rule = self.m.reference(Node::Def(by, levels));
            let rule = self.app(rule, &args);
            let whole = self.infer(cx, rule).ok()?;
            let all = self.open_some(whole, &[], usize::MAX).0.len();
            return Some((rule, whole, (0..all).map(|j| j + ends < all).collect()));
        }
        let Some([pairs, to, from, back]) = self.as_pairs(cx, ty, cases, way)? else {
            // no field: the first end, under the goal's arguments and one dimension for each level
            let end = self.index(ends + ends / 2 - 1);
            let mut body = (0..ends / 2).fold(end, |t, _| self.path(t));
            if let Some((dec, _)) = self.dec().filter(|_| decided) {
                let yes = self.m.data(dec).first_con;
                body = self.mk(Node::Con(yes, &[body]));
            }
            let (body, written) = (
                (0..ends).fold(body, |t, _| self.lam(t)),
                self.m.quote(cx, goal),
            );
            let rule = self.mk(Node::The(written, body));
            return Some((rule, self.infer(cx, rule).ok()?, vec![false; ends].into()));
        };
        let record = self.m.quote(cx, ty);
        let levels = [self.kan(cx, record)?, self.kan(cx, pairs)?];
        let retract = self.of_levels(level as usize - 1, &levels)?;
        let (d, levels) = self.m.terms.def(retract)?;
        let mut whole = self.m.def_type(d, Lenv::new(levels, cx.held()));
        // past these five arguments the lemma's type names neither function nor the proof
        for arg in [
            ty,
            self.m.eval_in(cx.env, pairs),
            Val::STAR,
            Val::STAR,
            Val::STAR,
        ] {
            whole = self.m.force(whole);
            whole = self.m.pi_cod(whole, arg);
        }
        let (x, [forth, hither]) = (self.m.name("x"), [1, 0].map(|x| self.index(x)));
        let [record_2, pairs_1, pairs_2, from] =
            [(record, 2), (pairs, 1), (pairs, 2), (from, 1)].map(|(it, by)| self.m.shift(it, by));
        let rule = self.app(retract, &[record_2, pairs_2, forth, hither, back]);
        let [there, here] =
            [(record, pairs_1), (pairs_1, record_2)].map(|(a, b)| self.m.out().pi(x, a, b));
        let rule = self.m.out().let_in(x, here, from, rule);
        Some((
            self.m.out().let_in(x, there, to, rule),
            whole,
            (0..=ends).map(|j| j == 0).collect(),
        ))
    }
}
