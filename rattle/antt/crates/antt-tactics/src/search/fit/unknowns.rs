// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An unknown takes its value from something at hand that proves a premise which names it.

use super::{Instance, Seeker};
use crate::matcher::{Binds, Key, Var, Vars};
use crate::search::proof::{By, Head, Making, Proof};
use crate::tc::RIGID;
use antt_values::{Map, Val, View};
use std::rc::Rc;

/// What a way to an unknown takes of `fits`.
pub const A_WAY: u32 = 10;

/// Of a rule with unknowns: what has come of holding a premise against a term with its type.
pub type Settled = Map<(usize, Val, Val), Option<Instance>>;

impl Instance {
    fn unknowns(&self) -> Vec<Var> {
        let unknown = |k: usize| {
            let (key, ty) = (Key::Rigid(self.stands[k]), self.types[k]);
            self.is_unknown(k).then_some(Var { key, own: 0, ty })
        };
        (0..self.filled.len()).filter_map(unknown).collect()
    }
}

impl Seeker<'_, '_, '_> {
    /// The ways in which a rule with unknowns goes on, in their order, each with what it takes of `fits`.
    pub fn ways(&mut self, it: &Instance, known: &mut Settled) -> Vec<(u32, Instance)> {
        let (mut ways, all) = (Vec::new(), it.filled.len());
        let open = |&j: &usize| it.premise[j] && it.filled[j].is_none();
        for j in (it.from..all).filter(open) {
            let found = self.settled_by(it, j, known);
            if found.is_empty() {
                continue;
            }
            ways.extend(found.into_iter().map(|it| (A_WAY, it)));
            self.rules.search.met.later_premises |= j + 1 < all;
            if self.rules.search.may.any_premise && j + 1 < all {
                let mut on = it.clone();
                on.from = j + 1;
                ways.push((A_WAY, on));
            }
            break;
        }
        if ways.is_empty() && it.open.is_empty() {
            let by_refl = (it.from..all).filter(open);
            let found = by_refl.filter_map(|j| self.settled_by_refl(it, j)).next();
            ways.extend(found.map(|it| (A_WAY, it)));
        }
        let first = it.filled.iter().position(Option::is_none);
        let looked_up = |&k: &usize| it.from == 0 && it.is_unknown(k) && it.in_brackets(k);
        if let Some(k) = first.filter(looked_up).filter(|_| it.open.is_empty())
            && self.rules.search.looks_up
            && let Some(found) = self.tc.look_up(self.cx, it.types[k])
        {
            let mut next = it.clone();
            next.filled[k] = Some(Proof::plain(found));
            let laid = self.lay(&mut next, &[], &[]);
            ways.extend(
                laid.and_then(|()| self.may_keep(next))
                    .map(|it| (A_WAY, it)),
            );
        }
        ways
    }

    /// The rule with premise `j` proved by each term at hand that tells an unknown.
    fn settled_by(&mut self, it: &Instance, j: usize, known: &mut Settled) -> Vec<Instance> {
        let ty = it.types[j];
        if it.open.is_empty() && !self.tc.names_a_rigid(ty) {
            return Vec::new();
        }
        let head = self.tc.m.force(ty);
        let head = self.tc.head_of(head);
        if matches!(self.tc.m.view(head), View::Var(l) if l >= RIGID) {
            return Vec::new();
        }
        let (vars, mut found, mut names) = (it.unknowns(), Vec::new(), None);
        // (a face that bears on a value has made another value of it)
        let (lasts, held) = (it.open.is_empty(), self.cx.held());
        let sought = Rc::<[Key]>::from_iter(vars.iter().map(|it| it.key));
        for (proof, its) in self.at_hand() {
            if !self.goes_on() {
                break;
            }
            let mut tells = |seeker: &mut Self| {
                seeker.may_become(ty, its).then_some(())?;
                if let Some(known) = known.get(&(j, proof.val, its)) {
                    return known.clone();
                }
                let key = (ty, its, held, sought.clone());
                let told = seeker.rules.search.told.get(&key).filter(|_| lasts);
                let told = (told.cloned()).unwrap_or_else(|| seeker.told_by(it, &vars, (ty, its)));
                let came = told.as_ref().and_then(|noted| {
                    (*names.get_or_insert_with(|| seeker.names_an_unknown(it, j))).then_some(())?;
                    seeker.settled(it, (j, proof, its), noted)
                });
                if seeker.tc.steps() <= seeker.rules.breaks_off_at() {
                    seeker.tc.m.holds_beside(size_of::<Instance>());
                    known.insert((j, proof.val, its), came.clone());
                    (seeker.rules.search.told).extend(lasts.then_some((key, told)));
                }
                came
            };
            found.extend(match proof.by {
                By::Given(k) => self.looks_at(k, tells),
                _ => tells(self),
            });
        }
        found
    }

    /// What may prove a premise that names an unknown, with its type: listed terms, hypotheses, fields and made facts, listed constants.
    fn at_hand(&mut self) -> Vec<(Proof, Val)> {
        let (listed, givens) = (self.listed(), &self.rules.has.givens);
        let mut all = Vec::from_iter((0..listed).map(|k| self.given_at(k)));
        all.extend(self.hypotheses.iter().rev().map(|it| (it.proof(), it.ty)));
        all.extend((listed..givens.len()).map(|k| self.given_at(k)));
        let is_given = |entry| givens[..listed].iter().any(|it| it.entry == Some(entry));
        let facts = self.rules.has.facts.clone();
        let constants = Vec::from_iter(facts.iter().filter(|it| {
            it.of.args.is_empty() && it.of.levels.is_empty() && !is_given(it.of.entry)
        }));
        for it in constants {
            let term = self.tc.lemma_term(&it.of.lemma, self.cx.depth, &[]);
            let val = self.tc.m.eval_in(self.cx.env, term);
            let term = (term, self.cx.depth);
            let made = self.keep(val, Making::Constant(term, it.fitted.clone()));
            all.push((made, it.of.whole));
        }
        all
    }

    /// What a term's type tells of the unknowns, if it tells any.
    fn told_by(&mut self, it: &Instance, vars: &[Var], both: (Val, Val)) -> Option<Binds> {
        let (vars, mut b) = (Vars::new(vars, &it.open, true), self.binds());
        (self.tc.instance_by_eta(self.cx, vars, both, &mut b)).then_some(())?;
        (!(b.terms.is_empty() && b.levels.is_empty() && b.joins.is_empty())).then_some(())?;
        // (the types are read for levels alone, so one that does not fit is passed over)
        for from in 0..b.terms.len() {
            let (had, lacks) = (b.terms.len(), |b: &Binds| !b.has_each_of(&it.open));
            self.through_types(vars, &mut b, from..from + 1, lacks);
            b.terms.truncate(had);
        }
        b.levels = b.levels_at_last(self.tc, self.cx, it.whole, &it.open, &[]);
        Some(b)
    }

    /// The rule with these notes put in, if `proof` then proves premise `j`.
    pub(super) fn settled(
        &mut self,
        it: &Instance,
        (j, proof, its): (usize, Proof, Val),
        noted: &Binds,
    ) -> Option<Instance> {
        let mut next = it.clone();
        if !noted.levels.is_empty() {
            next.shown.extend(&noted.levels);
            next.open.retain(|&p| !noted.has_each_of(&[p]));
            self.at_its_levels(&mut next)?;
        }
        let told = Vec::from_iter(it.stands.iter().map(|&l| noted.of(Key::Rigid(l))));
        self.lay(&mut next, &told, &[])?;
        self.converts(next.types[j], its).then_some(())?;
        let by = self.rules.search.origin(proof.by);
        self.proved_by(next, j, Proof { by, ..proof })
    }

    fn proved_by(&mut self, mut it: Instance, j: usize, proof: Proof) -> Option<Instance> {
        (it.filled[j], it.waits[j]) = (Some(proof), None);
        if it.named {
            self.lay(&mut it, &[], &[])?;
        }
        self.may_keep(it)
    }

    /// By conversion: the premise is another type at other values of the unknowns, and with the open levels one higher.
    fn names_an_unknown(&mut self, it: &Instance, j: usize) -> bool {
        let mut higher = it.clone();
        if !it.open.is_empty() {
            let above = |&p: &u32| (p, self.tc.m.level(0, vec![(p, 1)]));
            higher.shown.extend(it.open.iter().map(above));
            if self.at_its_levels(&mut higher).is_none() {
                return true;
            }
        }
        let mut ty = higher.whole;
        for k in 0..j {
            let Some((dom, pi)) = self.tc.term_pi(ty) else {
                return true;
            };
            let v = match it.filled[k] {
                Some(it) => it.val,
                None if it.premise[k] => self.tc.m.var(it.stands[k] as usize, dom),
                None => self.tc.rigid(dom).1,
            };
            ty = self.tc.m.pi_cod(pi, v);
        }
        let Some((other, _)) = self.tc.term_pi(ty) else {
            return true;
        };
        let was = std::mem::replace(&mut self.tc.m.reads_empty_types, true);
        let same = self.converts(it.types[j], other);
        self.tc.m.reads_empty_types = was;
        !same
    }

    /// The constant path, at a premise whose ends are written with one constructor, or at a field of a record with an unknown for an end.
    fn settled_by_refl(&mut self, it: &Instance, j: usize) -> Option<Instance> {
        self.tc.names_a_rigid(it.types[j]).then_some(())?;
        let (a, b, _) = self.tc.ends(it.types[j])?;
        let [x, y] = [a, b]
            .map(|it| self.tc.fold(it))
            .map(|it| self.tc.m.view(it));
        let unknown = |it| matches!(it, View::Var(l) if l >= RIGID);
        let alike = matches!((x, y), (View::Con(c, _), View::Con(d, _)) if c == d);
        (alike || matches!(it.head, Head::Body(_)) && (unknown(x) || unknown(y))).then_some(())?;
        self.rules.search.met.refl = true;
        self.rules.search.may.refl_settles.then_some(())?;
        let both = if self.tc.names_a_rigid(a) {
            (a, b)
        } else {
            (b, a)
        };
        (!self.tc.names_a_rigid(both.1)).then_some(())?;
        let noted = self.told_by(it, &it.unknowns(), both)?;
        let told = Vec::from_iter(it.stands.iter().map(|&l| noted.of(Key::Rigid(l))));
        let mut next = it.clone();
        self.lay(&mut next, &told, &[])?;
        let ty = self.tc.m.force(next.types[j]);
        (!self.tc.names_a_rigid(ty)).then_some(())?;
        let path = self.constant_path(ty)?;
        self.proved_by(next, j, path)
    }
}
