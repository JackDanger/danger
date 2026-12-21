// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Other readings of a lemma: at the instances that the types in sight have, at a successor, and with keys inside its end.

use super::facts::From;
use super::keys::{Anew, Lemma, Put, With};
use super::says::Says;
use super::terms::{Head, N};
use super::trail::kept;
use super::trail::{Number, Once, undone};
use super::{Search, Try};
use antt_values::{BitSet, Sort, Tag, Val};
use std::rc::Rc;

/// How many choices of types are tried for one lemma, and the steps that all look-ups for them may take.
const CHOICES: usize = 64;
const SHARE: u64 = 200_000;

undone! {
    pub struct InUse {
        /// the types of the terms in sight, how many terms have been looked at, and how many types and lemmas there were at the last look
        types: Once<N>,
        seen: Number,
        done: Number,
        read: Once<(u32, Vec<N>)>,
        /// the means and the number of lemmas at the last look for keys inside
        insides: Number,
    }
}

impl Search<'_, '_, '_> {
    /// See [`Lemma::bundles`]; its terms are those from `from` on.
    pub(super) fn bundles_of(&mut self, it: &Lemma, from: usize) -> BitSet {
        let mut all = BitSet::default();
        for n in (from as u32..self.terms.len() as u32).map(N) {
            let of = matches!(self.head(n), Head::Proj(_)).then(|| self.place(it, self.kid(n, 0)));
            let Some(k) = of
                .flatten()
                .filter(|&k| it.args[k].in_brackets && !all.has(k))
            else {
                continue;
            };
            let mut named = BitSet::from_iter([k]);
            for j in (0..=k).rev() {
                if named.has(j) {
                    named = named.or(&it.args[j].names);
                }
            }
            let told = |j: usize| {
                it.args[j].in_brackets || self.force(it.args[j].ty).as_universe().is_some()
            };
            if named.iter().all(told) {
                all = all.or(&named);
            }
        }
        all
    }

    /// A lemma on the fields of an instance fits no term once the instance has unfolded to a record, so it is read again at what the
    /// look-up finds for the types in sight.
    pub fn at_instances(&mut self) -> Try<bool> {
        let all = self.lemmas.all.iter().filter(|it| !it.bundles.is_empty());
        let all = Vec::from_iter(all.cloned());
        if all.is_empty() {
            return Ok(false);
        }
        while let Some(&n) = self.equal.seen.get(self.lemmas.anew.seen.at()) {
            self.lemmas.anew.seen.0 += 1;
            self.note_the_types(n);
        }
        let types = self.lemmas.anew.types.all().to_vec();
        let now = (types.len() << 16 | all.len()) as u64;
        if std::mem::replace(&mut self.lemmas.anew.done.0, now) == now {
            return Ok(false);
        }
        let mut some = false;
        for it in all {
            let (began, mut choices) = (self.steps(), vec![Vec::new()]);
            for _ in it.bundles.iter().filter(|&k| !it.args[k].in_brackets) {
                let longer = |had: &Vec<N>| {
                    Vec::from_iter(types.iter().map(|&ty| [&had[..], &[ty]].concat()))
                };
                choices = choices.iter().flat_map(longer).collect();
                choices.retain(|at| self.has_instances(&it, at));
                choices.truncate(CHOICES);
            }
            for at in choices {
                let key = (it.number, at);
                if self.lemmas.anew.read.insert(key.clone()) {
                    let read = self.anew(key, |s, at| s.at_types(&it, at))?;
                    some |= read.map_or(Ok(false), |it| self.comes_into_use(it, From::Instance))?;
                }
            }
            self.of_lemmas.spent_anew += self.steps() - began;
        }
        Ok(some)
    }

    /// Whether the look-up finds what these first types ask for.
    fn has_instances(&mut self, it: &Lemma, types: &[N]) -> bool {
        let key = (it.number, types.to_vec());
        let known = self.of_lemmas.found.get(&key).copied();
        let look = || self.of_lemmas.spent_anew < SHARE && self.instances_for(it, types).is_some();
        let has = known.unwrap_or_else(look);
        self.of_lemmas.found.insert(key, has);
        self.toil(1);
        has
    }

    fn anew(
        &mut self,
        key: (u32, Vec<N>),
        read: impl FnOnce(&mut Self, &[N]) -> Try<Option<Rc<Lemma>>>,
    ) -> Try<Option<Rc<Lemma>>> {
        Ok(kept!(self.of_lemmas.anew, key, {
            self.has_steps()?;
            read(self, &key.1)?
        }))
    }

    /// Notes the type of the term unless it is a function, the term itself if it is a type, and the type of its last argument if that
    /// is a function.
    fn note_the_types(&mut self, n: N) {
        let argument = (self.head(n) == Head::App).then(|| self.kid(n, 1));
        for (n, functions) in [(Some(n), false), (argument, true)] {
            let Some((n, ty)) = n.and_then(|n| Some((n, self.type_of(n).some()?))) else {
                continue;
            };
            let head = self.force(ty);
            if head.as_universe().is_some() {
                self.lemmas.anew.types.insert(n);
            } else if (head.tag() == Tag::Pi) == functions
                && matches!(self.tc.m.sort_of(self.cx.depth, ty), Sort::Kan(_))
            {
                let ty = self.read(ty, Val::NONE);
                self.lemmas.anew.types.insert(ty);
            }
        }
    }

    fn at_types(&mut self, it: &Lemma, types: &[N]) -> Try<Option<Rc<Lemma>>> {
        let Some((whole, levels, anew)) = self.instances_for(it, types) else {
            return Ok(None);
        };
        let marks = Vec::from_iter(it.args.iter().map(|it| it.in_brackets));
        let how = [it.listed, false, false];
        self.lemma(it.of, whole, (&marks, &levels), how, Some(anew))
    }

    /// The lemma's type, its open levels and what stands for its arguments, with these types for its first type arguments.
    fn instances_for<'l>(
        &mut self,
        it: &'l Lemma,
        types: &[N],
    ) -> Option<(Val, Vec<u32>, Anew<'l>)> {
        let places = it.bundles.iter().filter(|&k| !it.args[k].in_brackets);
        let (given, mut fixed) = (Vec::from_iter(places.zip(types)), Vec::new());
        for &(k, &ty) in &given {
            let at = self.force(it.args[k].ty).as_universe();
            let own = at
                .and_then(|l| self.tc.m.terms.atom(l))
                .filter(|p| p.1 == 0 && it.levels.contains(&p.0));
            if let (Some((p, _)), Sort::Kan(l)) =
                (own, self.tc.m.sort_of(self.cx.depth, self.node(ty).val))
            {
                fixed.push((p, l));
            }
        }
        let mut levels = it.levels.clone();
        levels.retain(|p| fixed.iter().all(|it| it.0 != *p));
        let open = Vec::from_iter(levels.iter().map(|&p| (p, self.tc.m.level_param(p))));
        let whole = self.lemma_at(it, &[&fixed[..], &open].concat())?.1;
        let (mut ty, mut put) = (whole, Vec::new());
        for k in 0..=it.bundles.last()? {
            let (dom, pi) = self.tc.term_pi(ty)?;
            let told = |j| put[j] != Put::Hole;
            let v = match given.iter().find(|it| it.0 == k) {
                Some(&(_, &ty)) => Some(Some(self.shown(ty)).filter(|&v| self.lies_in(v, dom))?),
                None if it.bundles.has(k)
                    && it.args[k].in_brackets
                    && it.args[k].names.iter().all(told) =>
                {
                    self.is_in_scope(dom).then_some(())?;
                    Some(self.look_up_here(dom)?)
                }
                None => None,
            };
            put.push(v.map_or(Put::Hole, Put::Given));
            ty = (self.tc.m).pi_cod(pi, v.unwrap_or(self.node(it.args[k].hole).val));
        }
        Some((whole, levels, (it, fixed, put)))
    }

    /// Brings the lemma into use with `put` for its arguments, once.
    fn read_again(&mut self, it: &Lemma, which: u32, put: Vec<Put>, inside: bool) -> Try<bool> {
        let key = (it.number, vec![N(u32::MAX), N(which)]);
        if !self.lemmas.anew.read.insert(key.clone()) {
            return Ok(false);
        }
        let marks = Vec::from_iter(it.args.iter().map(|it| it.in_brackets));
        let how = [it.listed, it.large, inside];
        let anew = Some((it, it.fixed.clone(), put));
        let read = self.anew(key, |s, _| {
            s.lemma(it.of, it.ty, (&marks, &it.levels), how, anew)
        })?;
        read.map_or(Ok(false), |it| self.comes_into_use(it, From::Instance))
    }

    /// Reads a function at hand at the successor of a number variable, if a key waits on that or the function ends in a dependent record.
    pub fn at_successors(&mut self) -> Try<bool> {
        let mut some = false;
        for it in self
            .lemmas
            .all
            .so_far()
            .into_iter()
            .filter(|it| !it.listed && it.number == it.origin)
        {
            let heads = (it.keys.iter().flat_map(|key| &key.calls)).map(|&n| self.spine(n).0);
            let matches = heads.filter(|&f| matches!(self.head(f), Head::Elim(_)));
            let waited = Vec::from_iter(matches.map(|f| self.kid(f, 0)));
            let a_pair = self.says(it.end) == Says::Record;
            for k in it.variables() {
                let x = it.args[k].hole;
                if (a_pair || waited.contains(&x)) && self.is_a_number(x) {
                    let put = [vec![Put::Hole; k], vec![Put::Successor]].concat();
                    some |= self.read_again(&it, k as u32, put, false)?;
                }
            }
        }
        Ok(some)
    }

    /// With the means for it, a lemma that ends in a dependent record or a truncation gets keys inside its end.
    pub(super) fn for_their_insides(&mut self) -> Try<bool> {
        let now = self.epoch() << 32 | self.lemmas.all.len() as u64;
        if std::mem::replace(&mut self.lemmas.anew.insides.0, now) == now {
            return Ok(false);
        }
        let mut some = false;
        for it in self.lemmas.all.so_far().into_iter().filter(|it| !it.inside) {
            let with = match self.says(it.end) {
                Says::Record => With::WiderFits,
                Says::Opaque if self.truncates(it.end).is_some() => With::Proofs,
                _ => continue,
            };
            if self.is_in_use(with) {
                let put = it.args.iter().map(|it| it.put).collect();
                some |= self.read_again(&it, u32::MAX, put, true)?;
            }
        }
        Ok(some)
    }
}
