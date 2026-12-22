// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a closed case teaches: its proof is a function of what the cases that it names have given, and serves wherever the same
//! is known.

use super::Search;
use super::cases::{Gives, Step};
use super::proof::{Of, P, Pf, Under};
use super::says::{Says, St};
use super::search::Goal;
use super::splits::Split;
use super::terms::Head;
use crate::int::Int;
use antt_values::{Map, Val};
use std::rc::Rc;

/// The most cases that one lesson names.
const CASES: usize = 24;
/// Past twice as many lessons, so many are kept: those that name the fewest cases, the latest first.
const KEPT: usize = 192;

struct Lesson {
    /// the goal that it proves, or the empty type
    end: Result<St, Val>,
    /// the innermost place that it names beside these cases
    within: Under,
    from: Rc<[Step]>,
    by: P,
    /// two of `from` that were not known when last looked at
    open: [usize; 2],
}

#[derive(Default)]
pub struct Lessons {
    all: Vec<Lesson>,
    /// what they last said, and how things stood then
    said: Option<([usize; 5], Vec<Step>)>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Known {
    Yes,
    No,
    Open,
}

/// What the lessons say of the case at hand.
pub enum Taught {
    Proof(P),
    /// cases that would be closed at once
    Shut(Vec<Step>),
}

impl Search<'_, '_, '_> {
    /// Any proof of the goal serves, however it is found.
    pub fn learns(&mut self, goal: Goal) -> bool {
        self.how.means.learns
            || match self.says(goal.is) {
                Says::Empty | Says::Le(..) => true,
                Says::Eq(a, _) if self.is_a_number(a) => true,
                Says::Eq(..) if self.ground => self.is_plainly_a_proposition(goal.is),
                _ => false,
            }
    }

    /// Notes the lesson of `p`, which closes the case at hand. Gives the proof to use in its place.
    pub fn teaches(&mut self, goal: Goal, p: P) -> P {
        let last = self.way.path.last().expect("a case").place;
        let absurd = matches!(self.proofs.row(p).is, Pf::Absurd(..));
        if !self.proofs.names(p, last) || !(absurd || self.learns(goal)) {
            return p;
        }
        let empty = self.says(goal.is) == Says::Empty;
        let (body, end) = match self.proofs.row(p).is {
            Pf::Absurd(no, empty, _) => (no, Err(empty)),
            _ if empty => (p, Err(self.ty(goal.is))),
            _ => (p, Ok(goal.is)),
        };
        if let Pf::App(f, _) = self.proofs.row(body).is
            && self.lessons.all.iter().rev().take(1).any(|it| it.by == f)
        {
            return p;
        }
        let needs = Vec::from_iter(self.proofs.places(self.proofs.row(body).needs));
        self.toil(needs.len() as u64);
        let of_the_goal = self.needs_of(self.ty(goal.is));
        let of_the_goal = self.proofs.places(of_the_goal).next();
        let (mut from, mut within) = (Vec::<Step>::new(), Under(0));
        for &place in &needs {
            let at = self.way.path.binary_search_by_key(&place, |it| it.place);
            let step = at.ok().map(|k| self.way.path[k].clone());
            let step = step.filter(|_| Some(place) > of_the_goal);
            match step.filter(|_| from.iter().all(|it| !self.is_stated_over(it, place))) {
                Some(step) => from.push(step),
                None => {
                    within = place;
                    break;
                }
            }
        }
        self.toil((needs.len() + from.len() * from.len()) as u64);
        let around = self.way.path.iter().filter(|it| it.place > within).count();
        if from.is_empty() || from.len() > CASES || from.len() == around && around > 1 {
            return p;
        }
        let of = Of::Type(end.map_or_else(|empty| empty, |it| self.ty(it)));
        let by = (from.iter()).fold(body, |it, step| {
            self.lam(step.place, &step.vars, it, Of::Untold)
        });
        from.reverse();
        let own = Vec::from_iter(from.iter().flat_map(|it| it.vars.to_vec()));
        let own = Vec::from_iter(own.into_iter().map(|x| self.variable(x)));
        let open = [from.len() - 1, 0];
        self.lessons.all.push(Lesson {
            end,
            within,
            from: from.into(),
            by,
            open,
        });
        let it = self.app(by, &own, of);
        end.map_or_else(|empty| self.absurd((it, empty), self.ty(goal.is)), |_| it)
    }

    /// What the case gives is stated over the variables of that place.
    fn is_stated_over(&self, it: &Step, place: Under) -> bool {
        let names = |x| self.proofs.has(self.proofs.var(x).needs, place);
        it.vars.iter().any(|&x| names(x))
    }

    fn stands_in(&mut self, it: &Step) -> Known {
        let Gives::Itself = it.gives else {
            return self.is_known(&it.gives);
        };
        match self.way.path.iter().rfind(|step| step.of == it.of) {
            Some(step) if step.k == it.k => Known::Yes,
            Some(_) => Known::No,
            None => Known::Open,
        }
    }

    pub fn is_known(&mut self, it: &Gives) -> Known {
        match it {
            Gives::Form(n, c) => match self.form(*n) {
                Some(form) if self.head(form) == Head::Con(*c) => Known::Yes,
                Some(_) => Known::No,
                None => Known::Open,
            },
            Gives::Says(all) => all.iter().fold(Known::Yes, |so_far, &it| match so_far {
                Known::No => so_far,
                _ => match self.is_said(it) {
                    Known::Yes => so_far,
                    its => its,
                },
            }),
            Gives::Itself => Known::Open,
        }
    }

    /// Whether the case has the statement, or its contrary, with no search.
    pub fn is_said(&mut self, it: St) -> Known {
        self.toil(1);
        match self.says(it) {
            Says::Eq(a, b) if self.same(a, b) => Known::Yes,
            Says::Eq(a, b) if self.known_apart(a, b) => Known::No,
            Says::Eq(..) => Known::Open,
            _ if self.known(it).is_some() => Known::Yes,
            Says::Le(a, b) => {
                let less = match self.numeral(a).map(|k| k - &Int::ONE) {
                    Some(k) => (!k.is_neg()).then(|| self.numeral_term(&k)),
                    None => (self.head(a) == Head::Suc).then(|| self.kid(a, 0)),
                };
                let less = less.map(|less| self.order(b, less));
                let mut contrary = less.into_iter().chain([self.below(b, a)]);
                match contrary.any(|it| self.known(it).is_some()) {
                    true => Known::No,
                    false => Known::Open,
                }
            }
            Says::Implies(a, end) if self.is_bottom(end) => match self.says(a) {
                Says::Eq(a, b) if self.same(a, b) => Known::No,
                _ => Known::Open,
            },
            _ => Known::Open,
        }
    }

    /// Adds the arguments that a lesson takes for this step.
    fn given(&mut self, it: &Step, to: &mut Vec<P>) {
        match &it.gives {
            Gives::Form(n, _) => {
                let form = self.form(*n).expect("a form");
                for field in self.fields(form).to_vec() {
                    to.push(self.term(field));
                }
                to.push(self.explain(*n, form));
            }
            Gives::Says(all) => {
                for &it in all.iter() {
                    to.push(match (self.known(it), self.says(it)) {
                        (Some(p), _) => p,
                        (_, Says::Eq(a, b)) => self.explain(a, b),
                        _ => unreachable!("known"),
                    });
                }
            }
            Gives::Itself => {
                let step = self.way.path.iter().rfind(|step| step.of == it.of);
                let vars = step.expect("a case").vars.clone();
                // A sum that is in sight by now has its equation besides.
                to.extend(vars.iter().take(it.vars.len()).map(|&x| self.variable(x)));
            }
        }
    }

    /// Each lesson is looked at through two steps that were open, so that most cost little.
    pub fn taught(&mut self, goal: Goal) -> Taught {
        let here = self.way.places.last().map_or(0, |it| it.0 as usize);
        let (joined, known) = (self.equal.joined.len(), self.facts.all.len());
        let now = [
            here,
            goal.is.0 as usize,
            joined,
            known,
            self.lessons.all.len(),
        ];
        if let Some((_, shut)) = self.lessons.said.as_ref().filter(|it| it.0 == now) {
            return Taught::Shut(shut.clone());
        }
        self.toil(self.lessons.all.len() as u64);
        let (all, alive) = (&mut self.lessons.all, &self.way.places);
        all.retain(|it| it.within == Under(0) || alive.binary_search(&it.within).is_ok());
        if all.len() > KEPT * 2 {
            all.reverse();
            all.sort_by_key(|it| it.from.len());
            all.truncate(KEPT);
        }
        let (mut shut, mut found, mut asked) = (Vec::new(), None, Map::default());
        for k in 0..self.lessons.all.len() {
            let it = &self.lessons.all[k];
            if it.end.is_ok_and(|end| end != goal.is) {
                continue;
            }
            let (from, was, mut open) = (it.from.clone(), it.open, Vec::new());
            let first = was.into_iter().take(from.len().min(2));
            let rest = (0..from.len()).filter(|j| !was.contains(j));
            for j in first.chain(rest) {
                let known = match &from[j].gives {
                    Gives::Says(all) if all.len() == 1 => {
                        *asked.entry(all[0]).or_insert_with(|| self.is_said(all[0]))
                    }
                    _ => self.stands_in(&from[j]),
                };
                match known {
                    Known::Yes => continue,
                    Known::No => open = vec![j, j],
                    Known::Open => open.push(j),
                }
                if open.len() == 2 {
                    break;
                }
            }
            let it = &mut self.lessons.all[k];
            match open[..] {
                [] => found = Some((it.by, it.end, from)),
                [j] => shut.push(from[j].clone()),
                [i, j] if i == j => it.open = [i, was[usize::from(was[0] == i)]],
                [i, j, ..] => it.open = [i, j],
            }
            if found.is_some() {
                break;
            }
        }
        let Some((by, end, from)) = found else {
            self.lessons.said = Some((now, shut.clone()));
            return Taught::Shut(shut);
        };
        let mut args = Vec::new();
        from.iter().for_each(|it| self.given(it, &mut args));
        let of = Of::Type(end.map_or_else(|empty| empty, |it| self.ty(it)));
        let it = self.app(by, &args, of);
        Taught::Proof(end.map_or_else(|empty| self.absurd((it, empty), self.ty(goal.is)), |_| it))
    }

    /// Among the shut cases, a split of which at most one case is left.
    pub fn all_but_settled(&mut self, shut: &[Step], goal: Goal) -> Option<Split> {
        for step in shut {
            let seen = match step.of {
                Split::Term(n) => self.is_seen(n) && self.may_be_split(n),
                Split::Order(a, b) | Split::Equal(a, b) => self.is_seen(a) && self.is_seen(b),
                Split::Sum(..) | Split::Family(..) => continue,
            };
            let mut its =
                Vec::from_iter(shut.iter().filter(|it| it.of == step.of).map(
                    |it| match it.gives {
                        Gives::Form(_, c) => c.0,
                        _ => 0,
                    },
                ));
            its.sort_unstable();
            its.dedup();
            self.toil(shut.len() as u64);
            if seen
                && self.way.path.iter().all(|it| it.of != step.of)
                && its.len() + 1 >= self.shape(step.of, goal.is).len()
            {
                return Some(step.of);
            }
        }
        None
    }
}
