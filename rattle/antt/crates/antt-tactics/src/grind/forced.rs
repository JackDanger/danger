// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What follows from a split in all its cases, and so is known with no branching: the one case that agrees with a match's known
//! result, the constant to which both cases come, and bounds that each case yields.

use super::cases::{Shape, Step};
use super::facts::From;
use super::proof::{Of, P, Under};
use super::says::{Says, St};
use super::search::Goal;
use super::splits::Split;
use super::terms::{Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::{Search, Stop, Try};
use crate::omega::kit::K;
use antt_values::{ConId, Set, Tag, Val, View};
use std::rc::Rc;

/// The steps in which a case of a match has to show its head, and a case of a split the orders that it states.
const A_LOOK: u64 = 500;
/// Cases are gone through for bounds if so many sums are open, or more terms than that; so many bounds are tried for each split.
const MANY: usize = 4;
const BOUNDS: usize = 12;
/// A split with more cases is not gone through.
const CASES: usize = 6;
/// The steps that the looks which find no bound may take in a search.
const IN_VAIN: u64 = 8_000;
/// The steps in which a bound has to follow in a case.
const A_BOUND: u64 = 1_000;

/// What a match comes to at one constructor.
#[derive(Clone, Copy, PartialEq)]
pub enum Branch {
    Con(ConId),
    Term(N),
    Empty,
    Untold,
}

impl Search<'_, '_, '_> {
    fn branches(&mut self, whole: N, of: N) -> Rc<[Branch]> {
        kept!(self.of_splits.branches, whole, {
            let (on, args) = (self.kid(of, 0), self.spine(whole).1);
            let (ty, mut all) = (self.type_head(on), Vec::new());
            let (frame, moves) = (self.node(of).val, self.is_leaned_on(of, 0));
            let plain = self.has_plain_cases(on);
            let (terms, args) = (&args, Vec::from_iter(args.iter().map(|&n| self.shown(n))));
            let Some((data, sort)) = self.data_of(ty) else {
                unreachable!("data")
            };
            for (con, k) in data.cons.iter().zip(0..).filter(|it| it.0.sort == sort) {
                // (at another type the case would be computed, and the arguments put, at the wrong type)
                if moves || !plain {
                    all.push(Branch::Untold);
                    continue;
                }
                let head = self.tc.a_look(A_LOOK, |tc| {
                    let mut fields = Vec::new();
                    for j in 0..con.fields.len() {
                        let ty = tc.m.entry_type(ty, k, j, |_, i| fields[i]);
                        fields.push(tc.rigid(ty).1);
                    }
                    let value = tc.m.con_value(ConId(data.first_con.0 + k), &fields);
                    let it = tc.m.replay(frame, value);
                    let it = tc.m.apps(it, args.iter().copied());
                    tc.m.force(it)
                });
                let head = head.or_broken(&self.broken).unwrap_or(Val::NONE);
                all.push(match self.view(head) {
                    View::Con(c, _) => Branch::Con(c),
                    View::Data(..) if self.tc.m.is_an_empty_type(head) => Branch::Empty,
                    _ if let Some(&n) = terms.iter().find(|&&n| self.node(n).val == head) => {
                        Branch::Term(n)
                    }
                    View::Nat(_) | View::Var(_) | View::Proj(..) if head.tag() != Tag::Flex => {
                        let it = self.read(head, Val::NONE);
                        match self.node(it).holes {
                            true => Branch::Untold,
                            false => Branch::Term(it),
                        }
                    }
                    _ => Branch::Untold,
                });
            }
            Rc::<[Branch]>::from(all)
        })
    }

    /// A match whose result is known, or that is a type with an element at hand, tells the form of what it waits for. Whether a fact
    /// was added.
    pub fn invert_matches(&mut self) -> Try<bool> {
        let mut found = false;
        for &(whole, of) in self.waiting().iter() {
            let (on, form) = (self.kid(of, 0), self.form(whole));
            found |= form.is_none() && self.ground && self.all_cases_agree(whole, of)?;
            if form.is_none() && !self.is_held(whole)
                || self.form(on).is_some()
                || self.splits.asked.contains(&whole)
                || self.waits_its_turn(whole)
                || !self.may_be_split(on)
            {
                continue;
            }
            let all = self.branches(whole, of);
            let stays = |s: &Self, it| match (it, form) {
                (Branch::Con(c), Some(form)) if c == s.kit.suc => {
                    !s.numeral(form).is_some_and(|it| it.is_zero())
                }
                (Branch::Con(c), Some(form)) => {
                    !matches!(s.head(form), Head::Con(d) if c != d && s.has_no_paths(c))
                }
                (Branch::Term(n), Some(form)) => !s.forms_differ(n, form),
                (Branch::Empty, None) => false,
                _ => true,
            };
            let left = Vec::from_iter((0..all.len()).filter(|&k| stays(self, all[k])));
            let compares = self.is_compare(on);
            if left.len() > 1 + usize::from(compares) {
                continue;
            }
            self.splits.asked.insert(whole);
            let says = match left[..] {
                [] => self.stated(self.kit.absurd),
                [k] => match self.a_constant(on, k) {
                    Some(it) => self.equation(on, it),
                    None if self.is_recursive(on) && self.recurs(of) => continue,
                    // (a value that a match on flat data gives is told whole by a split on that)
                    None if matches!(self.head(on), Head::Elim(_))
                        && self.is_flat(self.kid(on, 0)) =>
                    {
                        continue;
                    }
                    None => {
                        self.splits.forced.push(on);
                        continue;
                    }
                },
                _ => {
                    let (a, b) = (self.kid(on, 0), self.kid(on, 1));
                    if whole == of && left.iter().all(|&k| matches!(all[k], Branch::Con(_))) {
                        self.splits.settled.insert(of);
                    }
                    match left[..] {
                        [0, 1] => self.order(a, b),
                        [1, 2] => self.order(b, a),
                        _ => {
                            let it = self.equation(a, b);
                            self.denial(it)
                        }
                    }
                }
            };
            let proved =
                self.in_each_case(Split::Term(on), (says, true), &mut |s| s.at_sight(on, says));
            if let Ok(p) = proved {
                self.know(says, p, From::Case)?;
                found = true;
            }
            self.has_steps()?;
        }
        Ok(found)
    }

    /// A match on one of two constants, applied to arguments, is the constant to which both cases come. Whether that was new.
    fn all_cases_agree(&mut self, whole: N, of: N) -> Try<bool> {
        let on = self.kid(of, 0);
        if whole == of || self.form(on).is_some() || !self.has_two_constants(on) {
            return Ok(false);
        }
        let (c, to) = match self.branches(whole, of)[..] {
            [Branch::Con(c), Branch::Term(n)] | [Branch::Term(n), Branch::Con(c)] => (c, n),
            _ => return Ok(false),
        };
        let constant = |&it: &N| self.head(it) == Head::Con(c) && self.kids(it).is_empty();
        let Some(to) = self.form(to).filter(constant) else {
            return Ok(false);
        };
        let says = self.equation(whole, to);
        let proved = self.in_each_case(Split::Term(on), (says, false), &mut |s| {
            s.follow()?;
            match s.clash() {
                Some(no) => Ok(s.absurd(no, s.ty(says))),
                None if s.same(whole, to) => Ok(s.explain(whole, to)),
                None => Err(Stop::Open(None)),
            }
        });
        proved.map_or(Ok(false), |p| self.know(says, p, From::Case).map(|()| true))
    }

    /// Constructor number `k` of the term's type, if it has no field.
    fn a_constant(&mut self, on: N, k: usize) -> Option<N> {
        let ty = self.type_head(on);
        let (data, sort) = self.data_of(ty)?;
        let mut own = data.cons.iter().zip(0..).filter(|it| it.0.sort == sort);
        let (_, at) = own.nth(k).filter(|it| it.0.fields.is_empty())?;
        let value = self.tc.m.con_value(ConId(data.first_con.0 + at), &[]);
        Some(self.read(value, ty))
    }

    /// Follows the equations and what they make of the facts, without the arithmetic.
    fn follow_the_facts(&mut self) -> Try {
        loop {
            self.follow()?;
            if self.clash().is_some() || !self.take_in_what_is_new()? {
                return Ok(());
            }
        }
    }

    /// In a case of `on`: a proof of the statement from a clash, or from the form of `on`.
    fn at_sight(&mut self, on: N, says: St) -> Try<P> {
        self.follow_the_facts()?;
        let ty = self.ty(says);
        if let Some(no) = self.clash() {
            return Ok(self.absurd(no, ty));
        }
        // (with the steps or the terms used up, the value of the case was not read)
        let (form, said) = (self.form(on).ok_or(Stop::Open(None))?, self.says(says));
        let is = self.explain(on, form);
        match said {
            Says::Eq(_, to) if to == form => return Ok(is),
            Says::Le(..) | Says::Implies(..) => {}
            _ => return Err(Stop::Open(None)),
        }
        let Head::Con(c) = self.head(form) else {
            unreachable!("an answer of compare")
        };
        let [a, b] = [0, 1].map(|k| self.kid(on, k));
        let [x, y] = [a, b].map(|n| self.term(n));
        let answer = self.tc.m.con_ref(c).at as usize;
        // (the answer that was left out has to clash)
        let left_out = match said {
            Says::Le(less, _) => a != b && answer == 2 * usize::from(less == a),
            _ => answer == 1,
        };
        if left_out {
            return Err(Stop::Open(None));
        }
        let told = [K::CompareLt, K::CompareEq, K::CompareGt][answer];
        let told = self.by(told, &[x, y, is], Of::Untold);
        let Says::Le(less, more) = said else {
            return Ok(self.a_denial(answer / 2, [x, y], &[told], Of::Type(ty)));
        };
        let (contrary, up) = (self.below(more, less), less == a);
        let no = self.assuming(contrary, &mut |s, p| {
            let (which, proofs) = match (answer, up) {
                (1, _) => (usize::from(up), [p, told]),
                (_, true) => (2, [told, p]),
                _ => (2, [p, told]),
            };
            s.a_denial(which, [x, y], &proofs, Of::Type(s.kit.absurd))
        });
        let sides = if up { [x, y, no] } else { [y, x, no] };
        Ok(self.by(K::ByContra, &sides, Of::Type(ty)))
    }

    /// Where many splits are open: takes in the orders that one case of a split states and all its cases yield.
    pub fn bound_all_cases(&mut self, goal: Goal, sums: &[usize], awaited: &[N]) -> Try<bool> {
        if sums.len() < MANY && awaited.len() <= MANY || self.of_splits.in_vain > IN_VAIN {
            return Ok(false);
        }
        let mut all = Vec::new();
        for &(whole, of) in self.waiting().iter() {
            let (n, it) = (self.kid(of, 0), Split::Term(self.kid(of, 0)));
            self.toil(all.len() as u64 / 32);
            if !(all.contains(&it) || self.of_splits.unbounded.contains(&it) || self.is_compare(n))
                && (self.is_held(whole) || self.is_a_number(whole))
                && self.is_flat(n)
            {
                all.push(it);
            }
        }
        all.truncate(all.len() * usize::from(all.len() > MANY));
        let sums = sums
            .iter()
            .filter(|_| sums.len() >= MANY)
            .map(|&k| self.facts.sums[k]);
        all.splice(..0, sums.map(|(says, by)| Split::Sum(says, by)));
        all.retain(|it| {
            !self.splits.bounded.contains(it) && !self.of_splits.unbounded.contains(it)
        });
        all.retain(|&it| match it {
            Split::Sum(says, _) => {
                (self.sides_named(says).into_iter()).any(|n| self.is_a_number(n))
            }
            _ => true,
        });
        let (mut todo, mut found) = (Vec::from_iter(all.into_iter().rev()), false);
        let mut failed = Vec::<(Split, Vec<N>)>::new();
        while let Some(it) = (todo.pop()).filter(|_| self.of_splits.in_vain <= IN_VAIN) {
            self.splits.bounded.insert(it);
            let began = self.steps();
            let (named, bounded) = self.bounds_of(it, goal)?;
            if named.is_empty() {
                self.of_splits.unbounded.insert(it);
            }
            self.of_splits.in_vain += u64::from(bounded.is_empty()) * (self.steps() - began);
            // (a split may need the bound of another, whichever was met first)
            let meets =
                |s: &Self, its: &[N]| its.iter().any(|&n| bounded.iter().any(|&m| s.same(n, m)));
            todo.extend(
                failed
                    .extract_if(.., |it| meets(self, &it.1))
                    .map(|it| it.0),
            );
            self.toil((failed.len() * bounded.len()) as u64);
            found |= !bounded.is_empty();
            failed.extend(bounded.is_empty().then_some((it, named)));
        }
        Ok(found)
    }

    /// The unknowns of these numbers.
    fn unknowns(&self, of: impl Iterator<Item = (N, N)>) -> Vec<N> {
        let (mut todo, mut all) = (Vec::from_iter(of.flat_map(|(a, b)| [a, b])), Vec::new());
        let mut met = Set::default();
        while let Some(n) = todo.pop().filter(|_| all.len() < 64) {
            match self.head(n) {
                Head::Num(_) => {}
                _ if !met.insert(n) => {}
                Head::Suc | Head::Op(_) => todo.extend(self.kids(n)),
                _ => all.push(n),
            }
        }
        all
    }

    /// The unknowns in the orders that the cases state, and those for which a bound was found.
    fn bounds_of(&mut self, it: Split, goal: Goal) -> Try<(Vec<N>, Vec<N>)> {
        let bottom = self.stated(self.kit.absurd);
        let (shape, mut wanted) = (self.shape(it, bottom), Vec::new());
        for k in 0..shape.len() {
            let look = |s: &mut Self| {
                s.under(|s, at| s.stated_in((it, goal), &shape, (k, at), &mut wanted))
            };
            if shape.len() > CASES || !self.a_try(A_LOOK, look).unwrap_or(false) {
                return Ok(Default::default());
            }
        }
        wanted.retain(|&(a, b)| {
            let says = self.order(a, b);
            let here = [a, b].into_iter().all(|n| self.is_in_scope(self.shown(n)));
            here && self.known(says).is_none()
        });
        wanted.truncate(BOUNDS);
        let named = self.unknowns(wanted.iter().copied());
        let mut proofs = vec![Some(Vec::<(Step, P)>::new()); wanted.len()];
        for k in 0..shape.len() {
            if proofs.iter().all(Option::is_none) {
                return Ok((named, Vec::new()));
            }
            self.under(|s, place| {
                let step = s.enter(it, &shape, k, place)?;
                (wanted.iter()).for_each(|&(a, b)| [a, b].into_iter().for_each(|n| s.see(n)));
                s.open_the_case()?;
                s.settle()?;
                for (&(a, b), so_far) in wanted.iter().zip(&mut proofs) {
                    let says = s.order(a, b);
                    let p = match s.clash() {
                        _ if so_far.is_none() => continue,
                        Some(no) => Some(s.absurd(no, s.ty(says))),
                        None if s.value(a) <= s.value(b) => {
                            (s.a_try(A_BOUND, |s| s.follows_le(a, b))).unwrap_or(None)
                        }
                        None => None,
                    };
                    match (p, so_far.as_mut()) {
                        (Some(p), Some(all)) => all.push((step.clone(), p)),
                        _ => *so_far = None,
                    }
                }
                Ok(())
            })?;
        }
        let mut found = Vec::new();
        for (&(a, b), each) in wanted.iter().zip(proofs) {
            let (Some(each), says) = (each, self.order(a, b)) else {
                continue;
            };
            let alone = each.iter().find(|it| !self.proofs.names(it.1, it.0.place));
            let p = match alone {
                Some(it) => it.1,
                None => self.by_each_case(&shape, self.ty(says), each),
            };
            self.know(says, p, From::Case)?;
            found.push((a, b));
        }
        Ok((named, self.unknowns(found.into_iter())))
    }

    fn open_the_case(&mut self) -> Try {
        loop {
            self.follow_the_facts()?;
            if self.clash().is_some() || !self.open_a_layer()? {
                return Ok(());
            }
        }
    }

    /// Adds to `to` the orders that the case states between terms from outside it, an equation as two. Whether it states any, or is absurd.
    fn stated_in(
        &mut self,
        (it, goal): (Split, Goal),
        shape: &Shape,
        (k, place): (usize, Under),
        to: &mut Vec<(N, N)>,
    ) -> Try<bool> {
        let (facts, joined) = (self.facts.all.len(), self.equal.joined.len());
        self.enter(it, shape, k, place)?;
        self.open_the_case()?;
        if let Some(no) = self.clash() {
            let no = self.absurd(no, self.ty(goal.is));
            self.teaches(goal, no);
            return Ok(true);
        }
        let mut pairs = Vec::new();
        for k in facts..self.facts.all.len() {
            if let Says::Le(a, b) = self.says(self.facts.all[k].says) {
                pairs.push((a, b));
            }
        }
        for k in joined..self.equal.joined.len() {
            let (a, b) = self.equal.joined[k];
            if self.is_a_number(a) {
                pairs.extend([(a, b), (b, a)]);
            }
        }
        let any = !pairs.is_empty();
        for (a, b) in pairs {
            let outside = |s: &Self, n| !s.proofs.has(s.needs(n), place);
            let [a, b] = [a, b].map(|n| match outside(self, n) {
                true => Some(n),
                false => self.class(n).into_iter().find(|&m| outside(self, m)),
            });
            if let (Some(a), Some(b)) = (a, b)
                && a != b
                && !self.numeral(a).is_some_and(|it| it.is_zero())
                && !to.contains(&(a, b))
            {
                to.push((a, b));
            }
        }
        Ok(any)
    }
}
