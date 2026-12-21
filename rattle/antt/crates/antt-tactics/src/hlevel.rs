// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `hlevel` (s4 §4.13): `IsProp T`, `IsSet T`, `Discrete T` and `Dec (a ≡ b)` by the structure of the type. At each part every rule is tried, with no bound,
//! so the verdict hangs on no order. It ends by the question where a premise leads.

pub mod leads;
pub mod shape;

use crate::added::*;
use crate::lemma::{Arg, Lemma, argument_of};
use crate::no::{Class, Part};
use crate::rules::{Fact, Given as Term, Listed, Lists, Taken, Unopened};
use crate::search::fit::{Instance, Rule};
use crate::search::proof::Proof;
use crate::search::seeker::{Ending, Seeker};
use crate::search::{List, determined};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Cx, Node, Tag, Tm, Val, View};
use leads::{DECIDED, Leads};
use shape::{Cases, Sum, goes_by_cases};
use std::collections::VecDeque;
use std::rc::Rc;

/// The prelude's lemmas that `hlevel` names; from `FIRST_RULE` on they are its own rules.
pub(crate) const LEVELS: [&str; 14] = [
    "retract_prop",
    "retract_set",
    "always",
    "retract_discrete",
    "path_prop",
    "prop_path",
    "Σ_prop",
    "Σ_set",
    "Π_prop",
    "Π_set",
    "⊥_prop",
    "∥∥₁_prop",
    "×_discrete",
    "prop→set",
];
const ALWAYS: usize = 2;
const FIRST_RULE: usize = 4;
const EMPTY: usize = 10;

/// The listed rules and then `hlevel`'s own, and how many are listed.
#[derive(Clone)]
pub struct Rules(Vec<Fact>, usize);

/// The types of which the two speak, if both say one level.
pub fn of_one_level(tc: &mut Tc, cx: Cx, one: Val, other: Val) -> Option<(Val, Val)> {
    let ((b, its), (a, level)) = (tc.level_of(cx, other)?, tc.level_of(cx, one)?);
    (level == its).then_some((a, b))
}

/// Whether the type says a level under its binders.
pub fn says_a_level(tc: &mut Tc, cx: Cx, ty: Val) -> bool {
    tc.level_under(cx, ty, 2).is_some()
}

/// A step at a type that could lead on forever.
#[derive(Clone, Copy, PartialEq)]
enum Step {
    /// `Discrete T` is entered
    Entering,
    /// `Discrete T` is wanted for a goal `Dec (a ≡ b)`
    ByDiscrete,
    Anew,
}

struct Failed {
    goal: Tm,
    /// the types of the variables that were bound there
    bound: Vec<Tm>,
    /// under its two binders too
    inside: bool,
    /// the innermost step around it that barred a goal on the way: the failure holds while that does
    owed_to: Option<usize>,
}

struct Bound {
    ty: Val,
    told: Option<Tm>,
    /// `None`: it may prove something whatever is wanted
    ends_in: Option<Ending>,
    wants: Vec<Ending>,
}

/// A proof, or the statement that is left.
type Came = Res<Result<Val, Tm>>;
/// The goals from which a row of steps across leads here; `None`: no rule is applied that leaves a premise.
type Since<'s> = Option<&'s [Val]>;

#[derive(Default)]
struct Search {
    /// of each fact that carries a statement along a retract: the places of the two types, the two functions and the path
    retracts: Vec<Option<[usize; 5]>>,
    cases: Cases,
    listed: usize,
    /// what a goal that says no level may end in
    wanted: Vec<Ending>,
    /// the goals proved, each with how much was bound there
    proved: Vec<(Tm, usize, Val)>,
    bound: Vec<Bound>,
    failed: Vec<Failed>,
    /// the goals to which steps across have led and that are done with
    row: Vec<(Val, Option<Val>)>,
    /// where those of the innermost row begin
    row_from: usize,
    met_again: bool,
    deciding: Vec<(Val, Step)>,
    /// whether [`Search::by_discrete`] is tried, and whether it was wanted
    by_discrete: (bool, bool),
    barred_by: Vec<usize>,
    /// the rules that have failed at a premise that leads aside
    cut_at: Vec<usize>,
    /// such a premise is looked at again in normal form
    normal_forms: bool,
}

impl Seeker<'_, '_, '_> {
    fn end_of(&mut self, ty: Val) -> Ending {
        self.tc.end_of(ty, self.tc.cx.depth)
    }

    fn decides(&mut self, ty: Val) -> bool {
        let its = self.end_of(ty);
        self.tc
            .dec()
            .is_some_and(|(d, sort)| its == Ending(0, Some([0, d.0, sort])))
    }

    /// What those premises end in that say no level.
    fn wants(&mut self, args: &[Arg], premise: &[bool]) -> Vec<Ending> {
        let premises = args
            .iter()
            .zip(premise)
            .filter(|it| *it.1)
            .filter_map(|it| it.0.open());
        let others = Vec::from_iter(premises.filter(|var| !says_a_level(self.tc, self.cx, var.ty)));
        others.into_iter().map(|var| self.end_of(var.ty)).collect()
    }

    fn wanted_by(&mut self, ty: Val) -> Vec<Ending> {
        let (premise, args) = (
            self.tc.premises(self.cx, ty, &[]),
            self.tc.open_some(ty, &[], usize::MAX).0,
        );
        self.wants(&args, &premise)
    }

    /// With each variable told by its level, so that it reads alike in a longer context.
    fn told(&mut self, ty: Val) -> Tm {
        let (written, depth) = (self.tc.spelled(self.cx, ty, false), self.cx.depth);
        self.tc
            .m
            .substitute(written, &|m, x| m.out().var(depth - 1 - x))
    }

    fn carries_along_a_retract(&mut self, args: &[Arg]) -> Option<[usize; 5]> {
        let place = |tc: &mut Tc, ty: Val| {
            Some(tc.m.force(ty))
                .filter(|it| it.tag() == Tag::Var)
                .and_then(|it| argument_of(args, tc.key_of(it)?))
        };
        // each function of one argument: its place, where it comes from, and where it goes if that is no path
        let (mut maps, tc) = (Vec::new(), &mut *self.tc);
        for (j, var) in args
            .iter()
            .enumerate()
            .filter_map(|(j, arg)| Some((j, arg.open()?)))
        {
            if let (binds, end) = tc.open_some(var.ty, &[], usize::MAX)
                && let [Arg::Open(dom)] = binds[..]
                && let Some(from) = place(tc, dom.ty)
            {
                match tc.ends(end) {
                    Some(_) => maps.push((j, from, None)),
                    None => maps.extend(place(tc, end).map(|to| (j, from, Some(to)))),
                }
            }
        }
        let (back, a, _) = *maps.iter().find(|it| it.2.is_none())?;
        let (to, _, b) = *maps
            .iter()
            .find(|it| it.1 == a && it.2.is_some_and(|b| b != a))?;
        let (from, ..) = *maps.iter().find(|it| Some(it.1) == b && it.2 == Some(a))?;
        Some([a, b?, to, from, back])
    }

    /// The fact fitted at the pairs of what stands for its first type; and the pairs.
    fn along_a_retract(
        &mut self,
        (n, places): (usize, [usize; 5]),
        goal: Val,
        cases: &mut Cases,
        way: Option<usize>,
    ) -> Res<Option<(Tm, Instance)>> {
        let (cx, facts, mut noted) = (self.cx, self.rules.has.facts.clone(), self.binds());
        let fits = self.tc.instance(
            cx,
            facts[n].of.vars(self.rules.search.peels),
            (facts[n].proves, goal),
            &mut noted,
        );
        let record = noted.of(facts[n].of.open[places[0]].key).filter(|_| fits);
        // under a call at `Dec`, a premise that is other data may reach the witness
        let in_a_row = cases.in_a_row;
        cases.in_a_row |= record.is_some() && !cases.a_level && !self.decides(goal);
        let made = record.and_then(|ty| self.tc.as_pairs(cx, ty, cases, way));
        cases.in_a_row = in_a_row;
        let Some(Some(made)) = made else {
            return Ok(None);
        };
        let m = &mut *self.tc.m;
        let [pairs, to, from] = [0, 1, 2].map(|k| m.eval_in(cx.env, made[k]));
        let (back, mut proposed) = (
            m.eval_with(cx.env, &[to, from], made[3]),
            vec![None; facts[n].of.args.len()],
        );
        places[1..]
            .iter()
            .zip([pairs, to, from, back])
            .for_each(|(&place, made)| proposed[place] = Some(made));
        self.proposed = Some(proposed);
        let fitted = self.fits(&Rule::Fact(n), goal);
        Ok(fitted.map(|fitted| (made[0], fitted)))
    }

    /// What makes of a proof of `rest` the constant function from `dom`: a call, so that the proof stands under no binder.
    fn always(&mut self, dom: Val, rest: Val) -> Option<Val> {
        let kan = |ty| {
            if let antt_values::Sort::Kan(l) = self.tc.m.sort_of(self.cx.depth, ty) {
                Some(l)
            } else {
                None
            }
        };
        let [k, l] = [dom, rest].map(kan);
        let head = self.tc.of_levels(ALWAYS, &[k?, l?])?;
        let head = self.tc.m.eval_in(self.cx.env, head);
        Some(self.tc.m.apps(head, [dom, rest]))
    }
}

impl Search {
    fn serves(&self, j: usize) -> bool {
        self.bound[j].ends_in.is_none_or(|its| self.is_wanted(its))
    }

    fn is_wanted(&self, its: Ending) -> bool {
        self.wanted.iter().any(|it| it.may_agree(its))
    }

    fn bound_now(&mut self, seeker: &mut Seeker) -> Vec<Tm> {
        self.bound
            .iter_mut()
            .map(|it| *it.told.get_or_insert_with(|| seeker.told(it.ty)))
            .collect()
    }

    /// Whether the goal has failed where each variable that may prove something now was bound too, and each that is named was bound at the same place.
    fn failed_before(&mut self, seeker: &mut Seeker, goal: Tm, inside: bool) -> bool {
        let met = |it: &&Failed| it.goal == goal && (it.inside || !inside);
        if !self.failed.iter().any(|it| met(&it)) {
            return false;
        }
        let (now, depth, terms) = (
            self.bound_now(seeker),
            seeker.tc.cx.depth,
            seeker.tc.m.terms,
        );
        let mut named = vec![false; now.len()];
        for j in (0..=now.len()).rev() {
            if j == now.len() || named[j] || self.serves(j) {
                let told = *now.get(j).unwrap_or(&goal);
                named
                    .iter_mut()
                    .zip(depth..)
                    .for_each(|(named, l)| *named |= terms.mentions(told, l, l + 1));
            }
        }
        let was_bound = |it: &&Failed| {
            (0..now.len()).all(|j| {
                if named[j] {
                    it.bound.get(j) == Some(&now[j])
                } else {
                    !self.serves(j) || it.bound.contains(&now[j])
                }
            })
        };
        let holds = self
            .failed
            .iter()
            .rev()
            .filter(met)
            .find(was_bound)
            .map(|it| it.owed_to);
        self.barred_by.extend(holds.flatten());
        holds.is_some()
    }

    fn fails(&mut self, seeker: &mut Seeker, goal: Tm, inside: bool, from: usize) {
        let owed_to = self.barred_by[from..]
            .iter()
            .copied()
            .filter(|&at| at < self.deciding.len())
            .max();
        let bound = self.bound_now(seeker);
        self.failed.push(Failed {
            goal,
            bound,
            inside,
            owed_to,
        });
    }

    /// Whether the step is under way at this type. To want `Discrete T` where it has been entered is to go round.
    fn bars(&mut self, seeker: &mut Seeker, (ty, step): (Val, Step)) -> bool {
        let same = |it| it == step || (it, step) == (Step::Entering, Step::ByDiscrete);
        let at = self
            .deciding
            .iter()
            .rposition(|it| same(it.1) && seeker.converts(it.0, ty));
        self.barred_by.extend(at);
        at.is_some()
    }

    fn decided(&mut self) {
        self.deciding.pop();
        self.failed
            .retain(|it| it.owed_to.is_none_or(|at| at < self.deciding.len()));
    }

    fn prove(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
        seeker.tc.m.deeper();
        if let Some(proof) = seeker.closes(goal) {
            return Ok(Ok(proof.val));
        }
        let from = self.barred_by.len();
        let Some((ty, level)) = seeker.tc.level_of(seeker.cx, goal) else {
            return match self.entered(seeker, goal, since)? {
                Err(left) if since.is_some() => self.by_discrete(seeker, goal, left),
                came => Ok(came),
            };
        };
        match self.as_a_whole(seeker, goal, since)? {
            // something may fit what stands under the two binders; not again for one type
            Err(left) if level == DECIDED && !self.bars(seeker, (ty, Step::Entering)) => {
                let told = seeker.told(goal);
                if self.failed_before(seeker, told, true) {
                    return Ok(Err(left));
                }
                self.deciding.push((ty, Step::Entering));
                let inside = self.entered(seeker, goal, since)?;
                self.decided();
                if inside.is_err() && since == Some(&[]) {
                    self.fails(seeker, told, true, from);
                }
                Ok(inside.or(Err(left)))
            }
            came => Ok(came),
        }
    }

    /// `Dec (a ≡ b)` from `Discrete` of its type.
    fn by_discrete(&mut self, seeker: &mut Seeker, goal: Val, left: Tm) -> Came {
        let cx = seeker.cx;
        let Some((a, b, ty)) = seeker.tc.decides_a_path(cx, goal) else {
            return Ok(Err(left));
        };
        let barred = self.bars(seeker, (ty, Step::ByDiscrete));
        self.by_discrete.1 |= !barred;
        let tc = &mut *seeker.tc;
        let written = tc.m.quote(cx, ty);
        let Some(((dec, sort), level)) = (!barred && self.by_discrete.0)
            .then(|| tc.dec().zip(tc.kan(cx, written)))
            .flatten()
        else {
            return Ok(Err(left));
        };
        let (levels, [x, y], [first, second]) = (
            tc.m.levels(&[level]),
            ["x", "y"].map(|it| tc.m.name(it)),
            [1, 0].map(|x| tc.m.out().var(x)),
        );
        let (dec, [again, family]) = (
            tc.m.reference(Node::Data(dec, sort, levels)),
            [1, 3].map(|by| tc.m.shift(written, by)),
        );
        let between = tc.path_type(family, first, second);
        let decided = tc.app(dec, &[between]);
        let statement = [(y, again), (x, written)]
            .into_iter()
            .fold(decided, |t, (x, dom)| tc.m.out().pi(x, dom, t));
        let statement = tc.m.eval_in(cx.env, statement);
        self.deciding.push((ty, Step::ByDiscrete));
        let came = self.prove(seeker, statement, Some(&[]))?;
        self.decided();
        Ok(came
            .map(|proof| seeker.tc.m.apps(proof, [a, b]))
            .map_err(|other| {
                if left == seeker.written(goal) {
                    other
                } else {
                    left
                }
            }))
    }

    fn entered(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
        let (cx, pi) = (seeker.cx, seeker.tc.m.force(goal));
        if pi.tag() != Tag::Pi {
            return self.as_a_whole(seeker, goal, since);
        }
        let Some((dom, _)) = seeker.tc.term_pi(pi) else {
            return Ok(Err(seeker.written(goal)));
        };
        // an argument that the rest does not name, and that can prove nothing, is not bound
        let its = seeker.end_of(dom);
        let idle =
            !self.is_wanted(its) && !says_a_level(seeker.tc, cx, dom) && !seeker.decides(dom);
        if idle {
            let (under, x) = seeker.tc.m.assume(cx, dom);
            let rest = seeker.tc.m.pi_cod(pi, x);
            let written = seeker.rules.kept.written.of(
                seeker.tc,
                under,
                (rest, Val::NONE),
                crate::written::How::Folded,
            );
            if !seeker.tc.m.terms.mentions(written, 0, 1)
                && let rest = seeker.tc.m.eval_with(cx.env, &[Val::DEAD], written)
                && let Some(always) = seeker.always(dom, rest)
            {
                let came = self.prove(seeker, rest, since)?;
                // a later argument may have come to want it
                if came.is_ok() || !self.is_wanted(its) {
                    return Ok(came.map(|it| seeker.tc.m.app(always, it)));
                }
            }
        }
        let wants = seeker.wanted_by(dom);
        self.bound.push(Bound {
            ty: dom,
            told: None,
            ends_in: idle.then_some(its),
            wants,
        });
        while let Some(j) =
            (0..self.bound.len()).find(|&j| !self.bound[j].wants.is_empty() && self.serves(j))
        {
            self.wanted.append(&mut self.bound[j].wants);
        }
        let (in_the_row, mut inside) = (self.row.len(), Tm(0));
        let entered = seeker.enters(pi, |seeker, inner| {
            let met = self.met_again;
            let came = self.while_the_row_grows(seeker, inner, since, Self::prove)?;
            self.met_again |= met;
            Ok(came.map_err(|left| inside = left).ok())
        })?;
        self.bound.pop();
        self.row.truncate(in_the_row);
        self.proved.retain(|it| it.1 <= self.bound.len());
        Ok(entered.ok_or_else(|| {
            let (dom, name) = (
                seeker.written(dom),
                seeker.tc.m.terms.binder(seeker.tc.m.text_in(pi)),
            );
            seeker.tc.m.out().pi(name, dom, inside)
        }))
    }

    /// The attempt; and again, if it failed at a goal of the row that was under way, while each try proves another.
    fn while_the_row_grows(
        &mut self,
        seeker: &mut Seeker,
        goal: Val,
        since: Since,
        attempt: fn(&mut Self, &mut Seeker, Val, Since) -> Came,
    ) -> Came {
        loop {
            let had = self.row.len();
            self.met_again = false;
            let came = attempt(self, seeker, goal, since)?;
            let new = Vec::from_iter(self.row.drain(had..).filter(|it| it.1.is_some()));
            if came.is_ok() || !self.met_again || new.is_empty() {
                return Ok(came);
            }
            self.row.extend(new);
        }
    }

    fn as_a_whole(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
        let in_a_row = since.is_some_and(|it| !it.is_empty());
        if in_a_row {
            let mut met = since
                .unwrap_or_default()
                .iter()
                .map(|&it| (it, None))
                .chain(self.row[self.row_from..].iter().copied());
            if let Some((_, proof)) = met.find(|it| seeker.converts(goal, it.0)) {
                self.met_again |= proof.is_none();
                return Ok(proof.ok_or_else(|| seeker.written(goal)));
            }
        }
        let told = seeker.told(goal);
        // what happens to have been proved before is not at hand: the order would tell
        if let Some(it) = self
            .proved
            .iter()
            .find(|it| since.is_some() && it.0 == told)
        {
            return Ok(Ok(it.2));
        }
        if self.failed_before(seeker, told, false) {
            return Ok(Err(seeker.written(goal)));
        }
        let from = self.barred_by.len();
        let came = if since == Some(&[]) {
            let outer = (
                std::mem::replace(&mut self.row_from, self.row.len()),
                self.met_again,
            );
            let came = self.while_the_row_grows(seeker, goal, since, Self::by_the_rules)?;
            self.row.truncate(self.row_from);
            (self.row_from, self.met_again) = outer;
            came
        } else {
            self.by_the_rules(seeker, goal, since)?
        };
        self.row.extend(in_a_row.then_some((goal, came.ok())));
        match came {
            Ok(proof) if since.is_some() => self.proved.push((told, self.bound.len(), proof)),
            Err(_) if since.is_some() && !in_a_row => self.fails(seeker, told, false, from),
            _ => {}
        }
        Ok(came)
    }

    /// First what has no premise, then what no list brings. A rule that leads across is put off to the end; last, a data type as a sum.
    fn by_the_rules(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
        let (cx, plain) = (seeker.cx, since.is_none());
        let further = [since.unwrap_or_default(), &[goal]].concat();
        let (own, all, facts) = (
            self.listed,
            self.retracts.len(),
            seeker.rules.has.facts.clone(),
        );
        let across = |number: usize| [own, own + 1, all.wrapping_sub(1)].contains(&number);
        let found = seeker.rules_for(goal);
        let numbered = |rule: Rule| match &rule {
            Rule::Fact(n) => (*n, facts[*n].of.premise(seeker.tc).contains(&true), rule),
            Rule::Hypothesis(level, _, premise) => {
                (all + 1 + *level as usize, premise.contains(&true), rule)
            }
            _ => (all, true, rule),
        };
        let mut rules = Vec::from_iter(found.into_iter().chain([Rule::Shape(None)]).map(numbered));
        rules.sort_by_key(|&(n, takes, _)| (across(n), takes, !(own..=all).contains(&n)));
        let mut rules =
            VecDeque::from_iter(rules.into_iter().map(|it| (it.2, it.0, across(it.0), None)));
        let (ways, mut by_cases) = (
            self.cases.sums.as_ref().map_or(0, |sums| sums.len().max(1)),
            VecDeque::new(),
        );
        let (mut left, mut written, mut computed) = (Vec::new(), None, None);
        'rules: while let Some((mut rule, number, last, way)) =
            rules.pop_front().or_else(|| by_cases.pop_front())
        {
            let met = self.cases.met.len();
            let along = match &mut rule {
                Rule::Fact(n) if let Some(places) = self.retracts[*n] => {
                    seeker.along_a_retract((*n, places), goal, &mut self.cases, way)?
                }
                Rule::Shape(made) => {
                    *made = seeker.tc.by_its_shape(cx, goal, &mut self.cases, way);
                    None
                }
                _ => None,
            };
            if self.cases.met.len() > met && !plain {
                by_cases.extend((0..ways).map(|way| {
                    (
                        if number == all {
                            Rule::Shape(None)
                        } else {
                            Rule::Fact(number)
                        },
                        number,
                        true,
                        Some(way),
                    )
                }));
            }
            let (pairs, fitted) = match along {
                None if way.is_some() && number != all => continue,
                None => (None, seeker.fits(&rule, goal)),
                Some((pairs, fitted)) => (Some(pairs), Some(fitted)),
            };
            let Some(mut fitted) = fitted else { continue };
            let (a_sum, to_a_sum) = way.map_or((false, false), |_| self.cases.last);
            let tells = !last || number == own || way.is_some();
            while let Some(premise) = seeker.premise(&mut fitted) {
                let leads = match premise {
                    _ if across(number) => Leads::Across,
                    _ if !plain && !(own..=all).contains(&number) => {
                        let known =
                            written.get_or_insert_with(|| seeker.tc.wholes(cx, goal, false));
                        match seeker.tc.leads(cx, (known, pairs), premise, false) {
                            // a normal form may be long: it is read only if the premise is not at hand
                            Leads::Aside
                                if self.normal_forms
                                    && self.prove(seeker, premise, None)?.is_err() =>
                            {
                                let known = computed
                                    .get_or_insert_with(|| seeker.tc.wholes(cx, goal, true));
                                seeker.tc.leads(cx, (known, pairs), premise, true)
                            }
                            leads => leads,
                        }
                    }
                    _ => Leads::Down,
                };
                // from one sum to another is no step down
                let leads = match leads {
                    Leads::Down | Leads::Anew if a_sum && !seeker.tc.is_bare(cx, premise) => {
                        Leads::Aside
                    }
                    Leads::Down if a_sum => Leads::Across,
                    _ => leads,
                };
                if plain || leads == Leads::Across && !last {
                    rules.extend((!plain).then_some((rule, number, true, None)));
                    continue 'rules;
                }
                let anew = (leads == Leads::Anew)
                    .then(|| seeker.tc.statement(cx, goal, true))
                    .filter(|it| it.itself.is_none());
                let anew = anew.and_then(|it| Some((*it.subjects.last()?, Step::Anew)));
                let barred = anew.is_some_and(|it| self.bars(seeker, it));
                let anew = anew.filter(|_| !barred);
                let since = match leads {
                    _ if barred => None,
                    Leads::Aside => None,
                    Leads::Across => Some(&further[..]),
                    Leads::Down | Leads::Anew => Some(&[][..]),
                };
                self.deciding.extend(anew);
                let proved = self.prove(seeker, premise, since)?;
                if anew.is_some() {
                    self.decided();
                }
                if let Ok(proof) = proved {
                    fitted.fill(Proof::plain(proof));
                    continue;
                }
                self.cut_at.extend(since.is_none().then_some(number));
                // a sum is not shown, since the author did not write it; what a constructor's fields leave says more than the type itself
                let inside = (proved.err().map(|it| (it, premise)))
                    .filter(|it| tells && !(to_a_sum && it.0 == seeker.written(it.1)));
                let at = if way.is_some() && number == all {
                    0
                } else {
                    left.len()
                };
                left.splice(at..at, inside);
                continue 'rules;
            }
            if let Some(proof) = seeker.made(fitted) {
                return Ok(Ok(proof.val));
            }
        }
        // at a statement that is no path, a premise that ends in one is a side road
        let choice = left.len() > 1 && seeker.end_of(goal).0 == 0;
        let ahead = left.iter().find(|it| choice && seeker.end_of(it.1).0 == 0);
        Ok(Err(ahead
            .or(left.first())
            .map_or_else(|| seeker.written(goal), |it| it.0)))
    }

    /// The sums, if a data type has been met that can be seen as one.
    fn sums_if_wanted(&self, seeker: &mut Seeker) -> Option<Vec<Sum>> {
        let (tc, mut sums) = (&mut *seeker.tc, Vec::<Sum>::new());
        let met = Vec::from_iter(
            self.cases
                .met
                .iter()
                .map(|&d| (d, tc.m.data(d)))
                .filter(|it| goes_by_cases(it.1)),
        );
        (self.cases.a_set || !met.is_empty()).then_some(())?;
        for f in &seeker.rules.has.facts[..self.listed] {
            for it in tc.statement(seeker.cx, f.proves, false).subjects {
                let it = tc.m.force(it);
                if let View::Data(d, ..) = tc.m.view(it) {
                    sums.extend(tc.a_sum(d).filter(|it| !sums.contains(it)));
                }
            }
        }
        (self.cases.a_set
            || met
                .iter()
                .any(|it| it.1.cons.len() < 2 || sums.iter().any(|sum| sum.0 != it.0)))
        .then_some(sums)
    }
}

fn opened(tc: &mut Tc, heads: Vec<Unopened>, givens: &[Term]) -> Vec<Fact> {
    tc.opened_all(heads, givens, false)
        .map_or(Vec::new(), |it| it.1)
}

fn unopened(
    lemma: Lemma,
    entry: usize,
    ty: Val,
    levels: Rc<[u32]>,
    in_brackets: Rc<[bool]>,
) -> Unopened {
    Unopened {
        lemma,
        entry,
        back: false,
        ty,
        levels,
        in_brackets,
        taken: Taken::Fact {
            given: None,
            proves: false,
        },
    }
}

/// The lemmas, each once, opened anew.
fn anew<'f>(tc: &mut Tc, facts: impl Iterator<Item = &'f Fact>, givens: &[Term]) -> Vec<Fact> {
    let mut all = Vec::<Unopened>::new();
    for f in facts.map(|f| &f.of) {
        if !all.iter().any(|it| it.lemma == f.lemma) {
            all.push(unopened(
                f.lemma.clone(),
                f.entry,
                f.whole,
                f.levels.clone(),
                Rc::default(),
            ));
        }
    }
    opened(tc, all, givens)
}

/// A listed term has settled an argument of the lemma.
fn is_a_copy(it: &Fact) -> bool {
    it.of.settled.iter().any(Option::is_some)
}

fn and_its_own(tc: &mut Tc, mut facts: Vec<Fact>) -> Rules {
    let (listed, mut heads) = (facts.len(), Vec::new());
    for name in &LEVELS[FIRST_RULE..] {
        let Some(d) = tc.built_in(&format!("Prim.Derive.{name}")) else {
            continue;
        };
        let levels = Rc::<[u32]>::from_iter((0..tc.m.levels_of(d)).map(|j| tc.pattern_level(j)));
        let own = Vec::from_iter(levels.iter().map(|&p| tc.m.level_param(p)));
        let term = tc.def(d, &own);
        heads.extend(
            tc.type_of_lemma(tc.cx, term)
                .map(|ty| unopened(Lemma::Term(term), usize::MAX, ty, levels, Rc::default())),
        );
    }
    facts.extend(opened(tc, heads, &[]));
    Rules(facts, listed)
}

/// With `cx` for the call's context.
fn standing_in<T>(tc: &mut Tc, cx: Cx, work: impl FnOnce(&mut Tc) -> T) -> T {
    let outer = std::mem::replace(&mut tc.cx, cx);
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(tc)));
    tc.cx = outer;
    done.unwrap_or_else(|it| std::panic::resume_unwind(it))
}

/// Of another tactic's entries, those that are no functions or end in a level. Each: the lemma, its brackets, its type at level 0, how many levels it has of its own.
pub fn rules_of(tc: &mut Tc, cx: Cx, entries: &[(Lemma, Rc<[bool]>, Val, usize)]) -> Option<Rules> {
    standing_in(tc, cx, |tc| {
        let mut heads = Vec::new();
        for (lemma, in_brackets, at_0, own) in entries.iter().cloned() {
            if tc.m.force(at_0).tag() == Tag::Pi && !says_a_level(tc, cx, at_0) {
                continue;
            }
            let levels = Rc::<[u32]>::from_iter((0..own as u32).map(|j| tc.pattern_level(j)));
            let any = Vec::from_iter(levels.iter().map(|&p| tc.m.level_param(p)));
            let term = tc.lemma_term(&lemma, cx.depth, &any);
            let ty = if own == 0 {
                Some(at_0)
            } else {
                tc.type_of_lemma(cx, term)
            };
            heads.extend(ty.map(|ty| unopened(lemma, usize::MAX, ty, levels, in_brackets)));
        }
        let listed = opened(tc, heads, &[]);
        Some(and_its_own(tc, listed))
    })
}

pub fn by_these_rules(tc: &mut Tc, cx: Cx, rules: &Rules, goal: Val) -> Option<Tm> {
    standing_in(tc, cx, |tc| {
        proof(tc, (Vec::new(), Rc::default()), rules.clone(), goal, false).ok()
    })
}

pub fn hlevel(tc: &mut Tc, given: Given) -> Res<Made> {
    let list = List::read(tc, &given, true)?;
    determined(tc, "hlevel-goal-is-not-determined")?;
    // a lemma that a listed term has settled is wanted at other terms too
    let plain = anew(tc, list.facts.iter().filter(|it| is_a_copy(it)), &[]);
    let rules = and_its_own(tc, [&list.facts[..], &plain].concat());
    // (what is spelled as it is wanted comes first)
    let (listed, notes) = ((list.givens, list.listed), tc.notes.len());
    let mut found = proof(tc, listed.clone(), rules.clone(), tc.goal, true);
    if found.as_ref().is_err_and(|no| no.looked()) && tc.turns_to_eta() {
        tc.notes.truncate(notes);
        found = proof(tc, listed, rules, tc.goal, true);
    }
    found.map(Made::of)
}

fn proof(
    tc: &mut Tc,
    (givens, entries): (Vec<Term>, Rc<[Listed]>),
    Rules(facts, listed): Rules,
    goal: Val,
    heard: bool,
) -> Res<Tm> {
    let (cx, has) = (
        tc.cx,
        Lists {
            equations: Rc::default(),
            givens,
            facts: facts.into(),
        },
    );
    let mut rules = crate::rules::Rules::of(has.clone(), Rc::default(), entries);
    (rules.left, rules.rounds.second) = ((u32::MAX, u32::MAX), true);
    let it = &mut rules.search;
    (
        it.searches,
        it.peels,
        it.by_normal_forms,
        it.keeps_the_listed,
        it.looks_up,
    ) = (true, false, true, true, false);
    let (seeker, mut s) = (
        &mut Seeker::new(tc, &mut rules, cx),
        Search {
            listed,
            ..Search::default()
        },
    );
    for (n, f) in has.facts.iter().enumerate() {
        let premise = f.of.premise(seeker.tc);
        s.wanted.extend(seeker.wants(&f.of.args, premise));
        s.retracts.push(
            (n < listed && !is_a_copy(f))
                .then(|| seeker.carries_along_a_retract(&f.of.args))
                .flatten(),
        );
    }
    for ty in Vec::from_iter(seeker.hypotheses.iter().map(|it| it.ty)) {
        s.wanted.extend(seeker.wanted_by(ty));
    }
    // a goal that says no level and is no path may be data: it is taken only where an entry ends in the same constant or variable
    let (its, a_level) = (seeker.end_of(goal), says_a_level(seeker.tc, cx, goal));
    let mut entries = has.facts[..listed]
        .iter()
        .map(|it| it.proves)
        .chain(has.givens.iter().map(|it| it.ty))
        .chain(a_level.then_some(goal));
    let no_entry = its.0 == 0
        && (matches!(its.1, None | Some(Ending::RECORD | Ending::UNIVERSE))
            || !entries.any(|it| seeker.end_of(it) == its));
    s.by_discrete.0 = no_entry;
    let end = seeker.tc.open_some(goal, &[], usize::MAX).1;
    if no_entry && (a_level || seeker.tc.decides_a_path(cx, end).is_none()) {
        let mut no = No::new(
            Kind::TacticRefused,
            Class::CallIllFormed,
            "hlevel-goal-says-no-level",
            seeker.tc.at,
        )
        .with("goal", Part::says(cx, goal));
        no.says_little = Some(4);
        return Err(no);
    }
    s.wanted.extend((!a_level).then_some(its));
    // a code is a value that text may read, so it keeps the shape of the row
    let (in_a_row, mut copied) = (!a_level && !seeker.decides(goal), false);
    (s.cases.a_level, s.cases.in_a_row) = (a_level, in_a_row);
    let left = loop {
        let left = match s.prove(seeker, goal, Some(&[]))? {
            Ok(proof) => {
                let tc = &mut *seeker.tc;
                if (!a_level || its.0 == 0) && (tc.read_by_others() || tc.stands.unfoldable) {
                    tc.note(tc.at, "hlevel-is-read-by-others", Vec::new());
                }
                return Ok(tc.m.quote_at(cx, proof, goal));
            }
            Err(left) => left,
        };
        let peels = seeker.rules.search.peels;
        if seeker.rules.search.met_a_numeral.get() && !peels {
            seeker.rules.search.peels = true;
        } else if let Some(sums) = s
            .cases
            .sums
            .is_none()
            .then(|| s.sums_if_wanted(seeker))
            .flatten()
        {
            s.cases.sums = Some(sums);
        } else if !s.normal_forms && !s.cut_at.is_empty() {
            s.normal_forms = true;
        } else {
            let halved = s.cases.halved && !s.cases.in_a_row;
            if !halved && !std::mem::replace(&mut copied, true) {
                // a conclusion may have computed, so that only a listed term shows an argument
                let mut copies = anew(seeker.tc, has.facts[..listed].iter(), &has.givens);
                copies.retain(is_a_copy);
                let more = copies.len();
                seeker.rules.has.facts = [&has.facts[..listed], &copies, &has.facts[listed..]]
                    .concat()
                    .into();
                s.retracts
                    .splice(listed..listed, std::iter::repeat_n(None, more));
                s.listed = listed + more;
                if more == 0 && s.by_discrete != (false, true) {
                    break left;
                }
                s.by_discrete.0 |= more == 0;
            } else if !halved {
                if s.by_discrete != (false, true) {
                    break left;
                }
                s.by_discrete.0 = true;
            }
            (
                seeker.rules.search.peels,
                s.normal_forms,
                s.cases.sums,
                s.cases.in_a_row,
            ) = (false, false, None, halved || in_a_row);
        }
        s.cut_at.clear();
        s.failed.clear();
    };
    let no = No::new(
        Kind::NoProofFound,
        Class::NothingFound,
        "hlevel-no-evidence",
        seeker.tc.at,
    );
    if !heard {
        return Err(no);
    }
    seeker.tc.has_refused(&no);
    let (tc, facts) = (&mut *seeker.tc, &seeker.rules.has.facts);
    let value = tc.m.eval_in(cx.env, left);
    let of = [4, 2]
        .into_iter()
        .find_map(|own| tc.level_under(cx, value, own))
        .map(|it| tc.fold(it.0));
    let no_plain = of
        .is_some_and(|it| matches!(tc.m.view(it), View::Data(d, ..) if !tc.m.data(d).info().plain));
    // to unfold a definition may give it parts
    let waits = of
        .map(|it| tc.m.force(it))
        .is_some_and(|it| tc.is_stuck(it) && tc.head_of(it).tag() != Tag::Var);
    let vain = waits.then_some(Part::Tm(cx, left));
    let no = no.with("@vain", vain.unwrap_or(Part::Absent));
    let at = s
        .cut_at
        .first()
        .and_then(|&n| seeker.rules.listed.get(facts.get(n)?.of.entry))
        .map_or(Part::Absent, Listed::part);
    let no = no
        .with("left", Part::Tm(cx, left))
        .with("a_way_was_cut", Part::Flag(!s.cut_at.is_empty()))
        .with("at", at)
        .with("of_no_plain_type", Part::Flag(no_plain));
    if !seeker.tc.advises() {
        return Err(no);
    }
    // a proof that goes by how the goal is written
    (seeker.rules.search.by_normal_forms, s.normal_forms) = (false, false);
    s.failed.clear();
    Err(match s.prove(seeker, goal, Some(&[]))? {
        Ok(proof) => no.with(
            "@more",
            Part::Form(
                "hlevel-a-lemma-fits-as-written",
                vec![("proof", Part::Val(cx, proof))],
            ),
        ),
        Err(_) => no,
    })
}
