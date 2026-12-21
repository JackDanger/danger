// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a fit to instances: the variables that the key does not show, the levels, and the types.

use super::keys::{Fit, Instance, Key, Lemma, Put, Source};
use super::matching::{Lets, Top, Way};
use super::proof::{Of, P, Pf};
use super::terms::{Code, Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::{Search, Try};
use crate::matcher::{Binds, Key as Named, Vars};
use crate::omega::kit::Numerals;
use antt_values::{BitSet, Level, Node, Set, Sort, Tag, Tm, Val};
use std::rc::Rc;

/// The steps in which to match a variable's type, and to infer a term's type.
const A_LOOK: [u64; 2] = [5_000, 30_000];

type Levels = Vec<(u32, Level)>;

impl Search<'_, '_, '_> {
    /// Whether the case has what the key asks for beside its calls.
    pub fn is_due(&mut self, key: &Key, lemma: &Lemma, fit: &Fit) -> bool {
        let of = |x| self.place(lemma, x).map_or(Some(x), |k| fit.terms[k]);
        let known = key.known_equal.and_then(of);
        known.is_none_or(|x| self.same(fit.at[0], x) || self.of_one_value(x, fit.at[0]))
            && matches!(self.and_the_values(lemma, key, fit), Ok(Some(_)))
    }

    /// The fit, with what [`Key::is`] and [`Key::then`] tell. A term that the key's calls do not show is made, and comes into sight.
    fn and_the_values(&mut self, lemma: &Lemma, key: &Key, fit: &Fit) -> Try<Option<Way>> {
        let (mut shown, twice, closed) = (fit.terms.clone(), true, false);
        for &(side, value) in &key.is {
            let at = key.calls.iter().position(|&it| it == side);
            let term =
                (at.map(|k| fit.at[k])).or_else(|| self.part_at(lemma, (side, Val::NONE), &shown));
            // (ahead of its stage a key makes no new term of unknown value come into sight, at which it could fit again)
            term.into_iter().for_each(|it| self.add(it));
            let form = term.and_then(|it| self.form(it));
            let due = form.is_some() || !self.node(side).holes || self.may_bring_terms(lemma, key);
            if let Some(it) = term.filter(|_| due) {
                self.see(it);
            }
            let Some(form) = form else {
                return Ok(None);
            };
            match self
                .fits(
                    lemma,
                    (value, form),
                    shown,
                    (
                        Lets {
                            told: false,
                            twice,
                            closed,
                            follows: false,
                        },
                        1,
                    ),
                )?
                .pop()
            {
                Some(way) => shown = way,
                None => return Ok(None),
            }
        }
        for &part in &key.then {
            let (f, args) = self.spine(part);
            let Some(f) = self.place(lemma, f).and_then(|k| shown[k]) else {
                return Ok(None);
            };
            let (Top(head, had), mut found) = (self.top(f), None);
            for n in self
                .in_sight_at(Top(head, had + args.len() as u32))
                .to_vec()
            {
                if found.is_none() {
                    let how = (Lets::default(), 1);
                    found = self.fits(lemma, (part, n), shown.clone(), how)?.pop();
                }
            }
            match found {
                Some(way) => shown = way,
                None => return Ok(None),
            }
        }
        Ok(Some(shown))
    }

    /// A part of the lemma at these terms, if they have the right types and tell all that it names but for what the look-up finds.
    pub fn part_at(
        &mut self,
        lemma: &Lemma,
        (part, ty): (N, Val),
        shown: &[Option<N>],
    ) -> Option<N> {
        let mut notes = self.notes_of(lemma, shown);
        let levels = self.or_zero(lemma, &notes.levels);
        let v = self.checked_at(lemma, (part, 0), shown, (&mut notes.terms, &levels))?;
        Some(self.read(v, ty))
    }

    /// The same as a value. The variables before `from` are known to have their types. An earlier one is asked first, since the type
    /// of a later one is computed at it.
    fn checked_at(
        &mut self,
        lemma: &Lemma,
        (part, from): (N, usize),
        shown: &[Option<N>],
        (known, levels): (&mut Vec<(Named, Val)>, &Levels),
    ) -> Option<Val> {
        let at =
            |s: &mut Self, v, known: &[_]| (s.tc).written_in(s.cx, v, &lemma.vars, known, levels);
        let place = |it: (u32, N)| it.0.wrapping_sub(lemma.first) as usize;
        let all = self.holes_in(part).into_iter().map(place);
        let mut all = BitSet::from_iter(all.filter(|&k| k < lemma.args.len()));
        for k in (from..lemma.args.len()).rev() {
            if all.has(k) {
                all = all.or(&lemma.args[k].names);
            }
        }
        for k in all.iter().filter(|&k| k >= from) {
            let (arg, name) = (&lemma.args[k], named(lemma, k));
            // (as it is written, the type may name what it drops)
            let dom = at(self, arg.ty, known).or_else(|| {
                let ty = self.read(arg.ty, Val::NONE);
                at(self, self.shown(ty), known)
            })?;
            match known.iter().find(|it| it.0 == name) {
                Some(&(_, v)) => self.has_the_type(shown[k], v, dom).then_some(())?,
                None => {
                    let asks = arg.in_brackets && !self.tc.names_a_rigid(dom);
                    known.push((name, asks.then(|| self.an_instance_of(dom))??));
                }
            }
        }
        at(self, self.shown(part), known).filter(|&v| !self.tc.names_a_rigid(v))
    }

    /// Adds 0 for the levels that are not given.
    fn or_zero(&mut self, lemma: &Lemma, levels: &Levels) -> Levels {
        let zero = self.tc.m.level_nat(0);
        Vec::from_iter((levels.iter().copied()).chain(lemma.levels.iter().map(|&p| (p, zero))))
    }

    fn notes_of(&mut self, lemma: &Lemma, shown: &[Option<N>]) -> Binds {
        let mut notes = Binds::default();
        for k in lemma.variables() {
            (notes.terms).extend(shown[k].map(|n| (named(lemma, k), self.shown(n))));
        }
        notes.in_a_type = true;
        self.told_by_types(lemma, shown, &mut notes);
        notes
    }

    /// The well-typed instances at a fit: none, one, or a second at other levels.
    pub fn instances_at(&mut self, lemma: &Rc<Lemma>, key: &Key, fit: &Fit) -> Try<Vec<Instance>> {
        let Some(shown) = self.and_the_values(lemma, key, fit)? else {
            return Ok(Vec::new());
        };
        let notes = self.notes_of(lemma, &shown);
        let mut all = Vec::new();
        for (levels, for_levels) in self.levels_for(lemma, key, fit, &notes) {
            let it = self.typed_at(lemma, key, (&shown, &notes), &levels)?;
            all.extend(it.map(|it| Instance { for_levels, ..it }));
        }
        Ok(all)
    }

    /// Adds the variables and levels that the types of the terms tell.
    fn told_by_types(&mut self, lemma: &Lemma, shown: &[Option<N>], notes: &mut Binds) {
        let done = |notes: &Binds| {
            notes.terms.len() == lemma.vars.len() && notes.has_each_of(&lemma.levels)
        };
        let (cx, vars) = (self.cx, Vars::new(&lemma.vars, &lemma.levels, true));
        // (what is put for a type tells its level first)
        for types in [true, false] {
            let mut next = 0;
            while let Some(&(Named::Rigid(l), v)) = notes.terms.get(next).filter(|_| !done(notes)) {
                next += 1;
                let k = (l - lemma.first) as usize;
                let arg = &lemma.args[k];
                let open = (arg.names.iter()).any(|j| notes.of(named(lemma, j)).is_none());
                if types != arg.a_type || !open && notes.has_each_of(&lemma.levels) {
                    continue;
                }
                let ty = match shown[k] {
                    _ if let Some(l) = self.force(arg.ty).as_universe() => {
                        if let (Some((p, 0)), Sort::Kan(at)) =
                            (self.tc.m.terms.atom(l), self.tc.m.sort_of(cx.depth, v))
                            && lemma.levels.contains(&p)
                            && !notes.has_each_of(&[p])
                        {
                            notes.levels.push((p, at));
                            continue;
                        }
                        self.type_in(cx, v)
                    }
                    Some(n) => self.type_of(n).some(),
                    None if !self.is_in_scope(v) => {
                        (self.at_a_look(A_LOOK[1], |s| s.type_in(cx, v))).flatten()
                    }
                    None => (self.tc.a_look(A_LOOK[1], |tc| tc.type_in(cx, v)))
                        .or_broken(&self.broken)
                        .flatten(),
                };
                let Some(ty) = ty else { continue };
                let mut more = notes.clone();
                let fits = |tc: &mut crate::Tc| {
                    tc.instance(cx, vars, (arg.ty, ty), &mut more) && {
                        tc.read_on_late(cx, vars, (arg.ty, ty), &mut more);
                        true
                    }
                };
                if self.tc.a_look(A_LOOK[0], fits).or_broken(&self.broken) == Some(true) {
                    *notes = more;
                }
            }
        }
    }

    /// The levels of the first instance, and maybe of a second, which is marked.
    fn levels_for(
        &mut self,
        lemma: &Lemma,
        key: &Key,
        fit: &Fit,
        notes: &Binds,
    ) -> Vec<(Levels, bool)> {
        if notes.has_each_of(&lemma.levels) {
            return vec![(notes.levels.clone(), false)];
        }
        // (what calls of names tell, and what matches tell)
        let (mut met, mut text) = ([Vec::new(), Vec::new()], true);
        for (&call, &term) in key.calls.iter().zip(&fit.at) {
            let a_match = matches!(self.head(self.spine(call).0), Head::Elim(_));
            met[usize::from(a_match)].extend(self.levels_met(call, term));
            text &= self.node(term).of_the_text;
        }
        let known = self.solved(lemma, (&met[0], text), &notes.levels);
        let known = known.unwrap_or_else(|| notes.levels.clone());
        let mut second = (self.solved(lemma, (&met[1], text), &known)).unwrap_or_default();
        let besides = known[notes.levels.len()..].to_vec();
        let (terms, mut joined) = (self.tc.m.terms, notes.clone());
        let sought = |l| terms.level_pairs(l).any(|it| lemma.levels.contains(&it.0));
        let joins = met[0]
            .iter()
            .filter(|it| terms.atom(it.0).is_none() && sought(it.0));
        joined.joins.extend(joins);
        let first = joined.levels_at_last(self.tc, self.cx, lemma.ty, &lemma.levels, &besides);
        let open = |all: &Levels| lemma.levels.iter().any(|p| all.iter().all(|it| it.0 != *p));
        if second.is_empty() && open(&first) {
            second = self.shown_by_a_hypothesis(lemma, notes, &first);
        }
        let other = open(&first) && !second.is_empty();
        let mut all = vec![(first, false)];
        all.extend(other.then_some((second, true)));
        all
    }

    /// The levels at like places of a call and of the term that it fits.
    fn levels_met(&mut self, call: N, term: N) -> Vec<(Level, Level)> {
        let (mut todo, mut seen, mut met) = (vec![(call, term)], Set::default(), Vec::new());
        while let Some((p, t)) = todo.pop() {
            self.toil(1);
            if !self.node(p).holes || matches!(self.head(p), Head::Hole(_)) || !seen.insert((p, t))
            {
                continue;
            }
            let top = self.top(p);
            let like = ([t].into_iter().chain(self.class_alike(t))).find(|&it| self.top(it) == top);
            let Some(t) = like.filter(|&it| self.kids(it).len() == self.kids(p).len()) else {
                continue;
            };
            let terms = self.tc.m.terms;
            match (self.head(p), self.head(t)) {
                (Head::Const(_, a), Head::Const(_, b))
                | (Head::Data(_, _, a), Head::Data(_, _, b))
                | (Head::Record(_, a), Head::Record(_, b)) => {
                    met.extend(pairs(terms.levels(a), terms.levels(b)));
                }
                (Head::Type(a), Head::Type(b)) => met.push((a, b)),
                (Head::Code(_, a), Head::Code(_, b)) | (Head::Unknown(a), Head::Unknown(b)) => {
                    self.levels_in_texts(a, b, &mut met)
                }
                _ => {}
            }
            todo.extend(self.side_by_side(p, t).into_iter().rev());
        }
        met
    }

    fn levels_in_texts(&mut self, a: Tm, b: Tm, met: &mut Vec<(Level, Level)>) {
        let (terms, mut todo, mut seen) = (self.tc.m.terms, vec![(a, b)], Set::default());
        while let Some((a, b)) = todo.pop() {
            self.toil(1);
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            match (
                terms.node(a),
                terms.node(b),
                terms.levels_at(a).zip(terms.levels_at(b)),
            ) {
                (Node::Type(k), Node::Type(l), _) => met.push((k, l)),
                (.., Some((k, l))) => met.extend(pairs(terms.levels(k), terms.levels(l))),
                _ => todo.extend(pairs(terms.children(a), terms.children(b))),
            }
        }
    }

    /// More levels, if with them the lemma's levels agree with those met and, away from the `text`, climb no higher than it does.
    fn solved(
        &mut self,
        lemma: &Lemma,
        (met, text): (&[(Level, Level)], bool),
        known: &Levels,
    ) -> Option<Levels> {
        let mut all = known.clone();
        for &(p, at) in met {
            if let Some((p, by)) = self.tc.m.terms.atom(p)
                && lemma.levels.contains(&p)
                && all.iter().all(|it| it.0 != p)
            {
                all.push((p, self.lowered(at, by.into())?));
            }
        }
        let terms = self.tc.m.terms;
        // (if just one open level of a join stands only in joins, it is put at the level of the join)
        for &(p, at) in met.iter().filter(|it| terms.atom(it.0).is_none()) {
            let open = |q: &u32| lemma.levels.contains(q) && all.iter().all(|it| it.0 != *q);
            let open = Vec::from_iter(terms.level_pairs(p).map(|it| it.0).filter(open));
            if let [q] = self.tc.only_in_joins(self.cx, lemma.ty, &open)[..] {
                let by = terms
                    .level_pairs(p)
                    .find(|it| it.0 == q)
                    .map_or(0, |it| it.1);
                all.extend(self.lowered(at, by).map(|l| (q, l)));
            }
        }
        let height =
            |l| (terms.level_pairs(l).map(|it| it.1)).fold(terms.level_constant(l), u64::max);
        let most = if text { u64::MAX } else { self.highest_level() };
        let whole = self.or_zero(lemma, &all);
        let joined = |l| {
            terms.atom(l).is_none()
                && terms
                    .level_pairs(l)
                    .any(|it| all.iter().all(|had| had.0 != it.0))
        };
        let agree = (met.iter()).all(|&(p, at)| {
            height(at) <= most && (joined(p) || self.tc.level_with(p, &whole) == at)
        });
        (agree && all.len() > known.len()).then_some(all)
    }

    fn lowered(&mut self, l: Level, by: u64) -> Option<Level> {
        let terms = self.tc.m.terms;
        let pairs = Option::from_iter(
            terms
                .level_pairs(l)
                .map(|(p, k)| Some((p, k.checked_sub(by)?))),
        )?;
        let less = (self.tc.m).level(terms.level_constant(l).saturating_sub(by), pairs);
        (self.tc.m.out().level_raised(less, by, 0) == l).then_some(less)
    }

    /// The greatest `+ n` among the levels of names that the text applies.
    fn highest_level(&mut self) -> u64 {
        let (terms, mut most) = (self.tc.m.terms, 0);
        for k in 0..self.terms.len() as u32 {
            if let (Head::Const(_, ls) | Head::Data(_, _, ls) | Head::Record(_, ls), true) =
                (self.head(N(k)), self.node(N(k)).of_the_text)
            {
                let each = terms.levels(ls).iter();
                let each = each.flat_map(|&l| {
                    (terms.level_pairs(l).map(|it| it.1)).chain([terms.level_constant(l)])
                });
                most = each.fold(most, u64::max);
            }
        }
        self.toil(self.terms.len() as u64 / 8);
        most
    }

    /// The levels at which a premise fits the first term in sight that it can.
    fn shown_by_a_hypothesis(&mut self, lemma: &Lemma, notes: &Binds, known: &Levels) -> Levels {
        for premise in lemma.premises() {
            let p = self.type_term(premise);
            let top = self.top(p);
            for t in self.in_sight_at(top).to_vec() {
                let from = Vec::from_iter((0..lemma.args.len()).map(|k| {
                    let v = notes.of(named(lemma, k))?;
                    Some(self.read(v, Val::NONE))
                }));
                if self
                    .fits(lemma, (p, t), from, (Lets::default(), 1))
                    .is_ok_and(|it| !it.is_empty())
                {
                    let met = self.levels_met(p, t);
                    if let Some(found) = self.solved(lemma, (&met, true), known) {
                        return found;
                    }
                }
            }
        }
        Vec::new()
    }

    /// The lemma and its type at these levels, with 0 for those that are not given.
    pub(super) fn lemma_at(&mut self, lemma: &Lemma, levels: &Levels) -> Option<(P, Val)> {
        let k = match lemma.of {
            Source::AtHand(p) => return Some((p, lemma.ty)),
            Source::List(k) => k as usize,
        };
        let zero = self.tc.m.level_nat(0);
        let (entry, cx) = (&self.call.list[k], self.call.cx);
        let of = |p: &u32| lemma.fixed.iter().chain(levels).find(|it| it.0 == *p);
        let own = (entry.function.levels.iter()).map(|p| of(p).map_or(zero, |it| it.1));
        let own = Vec::from_iter(own);
        let key = (lemma.origin, self.tc.m.levels(&own));
        kept!(self.of_lemmas.at_levels, key, {
            let term = self.tc.lemma_term(&entry.head, cx.depth, &own);
            let ty = match own.is_empty() {
                true => Some(lemma.ty),
                false => self.tc.type_of_lemma(cx, term),
            };
            ty.map(|ty| (self.pf(Pf::Tm(term), Of::Type(ty)), ty))
        })
    }

    /// What fills a `⦃ ⦄` where the call stands. A type that names what the search has bound is asked for only where any term serves.
    fn an_instance_of(&mut self, ty: Val) -> Option<Val> {
        self.is_in_scope(ty).then_some(())?;
        match self.bound_in(ty).is_empty() {
            true => self.tc.look_up(self.call.cx, ty),
            false if self.call.takes_any_term(self.tc) => self.look_up_here(ty),
            false => None,
        }
    }

    /// The instance, if each variable gets a term of its type.
    fn typed_at(
        &mut self,
        lemma: &Lemma,
        key: &Key,
        (shown, notes): (&[Option<N>], &Binds),
        levels: &Levels,
    ) -> Try<Option<Instance>> {
        let Some((head, whole)) = self.lemma_at(lemma, levels) else {
            return Ok(None);
        };
        let mut known = notes.terms.clone();
        let levels = self.or_zero(lemma, levels);
        let mut settled = Vec::from_iter(key.settled.iter().copied().rev());
        let (mut ty, mut terms, mut values) = (whole, Vec::new(), Vec::new());
        for (k, arg) in lemma.args.iter().enumerate() {
            let Some((dom, pi)) = self.tc.term_pi(ty) else {
                return Ok(None);
            };
            let had = |known: &[(Named, Val)]| {
                (known.iter().find(|it| it.0 == named(lemma, k))).map(|it| it.1)
            };
            while arg.is_a_variable()
                && had(&known).is_none()
                && let Some((x, by)) = settled.pop()
            {
                let v = self.checked_at(lemma, (by, k), shown, (&mut known, &levels));
                let Some(v) = v.map_or(Ok(None), |v| self.settled_by(key, by, v))? else {
                    return Ok(None);
                };
                known.push((named(lemma, x as usize), v));
            }
            let mut term = had(&known);
            if let Put::Given(v) = arg.put {
                term = Some(v);
            } else if term.is_some_and(|v| !self.has_the_type(shown[k], v, dom)) {
                return Ok(None);
            } else if term.is_none() && arg.in_brackets {
                term = self.an_instance_of(dom);
                if let (None, Some(_)) = (term, arg.premise) {
                    let says = self.stated(dom);
                    term = self.at_hand(says).map(|p| self.as_value(p, dom));
                }
                known.extend(term.map(|v| (named(lemma, k), v)));
            }
            if term.is_none() && arg.premise.is_none() {
                return Ok(None);
            }
            let mut value = shown[k];
            if arg.put == Put::Successor {
                (term, value) = (term.map(|v| self.tc.m.con_value(self.kit.suc, &[v])), None);
            }
            // (a record that the look-up gives is told by the types, and is not read)
            let told = |s: &mut Self, v| arg.in_brackets && s.force(v).tag() == Tag::Rec;
            if let Some(v) =
                term.filter(|&v| value.is_none() && arg.premise.is_none() && !told(self, v))
            {
                value = Some(self.read(v, dom));
            }
            ty = (self.tc.m).pi_cod(pi, term.unwrap_or(self.node(arg.hole).val));
            terms.push(term);
            values.push(value);
        }
        let costly = (lemma.powers.iter()).any(|&it| self.would_cost_too_much(lemma, it, &values));
        Ok((!costly).then_some(Instance {
            lemma: lemma.origin,
            head,
            ty: whole,
            terms,
            values,
            for_levels: false,
        }))
    }

    /// `v` is what `by` comes to.
    fn settled_by(&mut self, key: &Key, by: N, v: Val) -> Try<Option<Val>> {
        if !key.at_the_greatest || !self.is_a_number(by) {
            return Ok(Some(v));
        }
        let bound = self.read(v, self.kit.numbers);
        self.see(bound);
        let most = self.greatest(bound)?;
        Ok((most.map(|n| self.numeral_term(&n))).map(|n| self.node(n).val))
    }

    fn has_the_type(&mut self, term: Option<N>, v: Val, dom: Val) -> bool {
        let tells = |n| {
            !matches!(
                self.head(n),
                Head::Con(_) | Head::Rec(_) | Head::Code(Code::Lam, _)
            )
        };
        match (term.filter(|&n| tells(n))).and_then(|n| self.type_of(n).some()) {
            Some(ty) => self.one_type(ty, dom),
            None => self.lies_in(v, dom),
        }
    }

    /// The powers and shifts among the terms from `from` on whose second argument names a variable, but for those that a match may drop.
    pub(super) fn powers_in(&mut self, from: usize) -> Vec<N> {
        let all = (from as u32..self.terms.len() as u32).map(N);
        let grows = |&n: &N| self.may_be_long(n);
        let waits = |&n: &N| {
            matches!(
                self.head(self.spine(n).0),
                Head::Code(Code::Cases, _) | Head::Elim(_)
            )
        };
        let waiting = Set::from_iter(
            all.clone()
                .filter(waits)
                .flat_map(|n| self.kids(n))
                .copied(),
        );
        all.filter(|n| grows(n) && self.node(self.kid(*n, 1)).holes && !waiting.contains(n))
            .collect()
    }

    /// At these terms the power would be computed, and the steps that are left do not pay for it. Inner powers are asked first.
    fn would_cost_too_much(&mut self, lemma: &Lemma, power: N, values: &[Option<N>]) -> bool {
        let holes = self.holes_in(power);
        let value = |(l, hole): (u32, N)| {
            let it = (*values.get(l.wrapping_sub(lemma.first) as usize)?)?;
            Some((self.node(hole).val, self.node(it).val))
        };
        let by = Vec::from_iter(holes.into_iter().filter_map(value));
        let [y, x] = [1, 0].map(|k| {
            let it = self.tc.m.replaced(self.node(self.kid(power, k)).val, &by);
            let it = self.force(it);
            self.tc.number(it)
        });
        let grows = self.operation(power).is_some();
        (x.zip(y)).is_some_and(|(x, y)| self.costs_too_much(grows, &x, &y))
    }
}

fn pairs<T: Copy>(a: &[T], b: &[T]) -> impl Iterator<Item = (T, T)> {
    a.iter().copied().zip(b.iter().copied())
}

fn named(lemma: &Lemma, k: usize) -> Named {
    Named::Rigid(lemma.first + k as u32)
}
