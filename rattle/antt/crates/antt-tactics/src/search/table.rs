// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search with one set of means. It walks depth first under a height that rises from 0, so the shallowest proof is found,
//! and of those the first by rank. A table keeps what does not turn on the height: the goals, what closes them, the rules that
//! fit and where they lead. So a higher walk pays the matcher at new goals alone, and so does the next search of the call.
//!
//! The walk is depth-first iterative deepening (Korf 1985; for proofs, Stickel 1988), over a table of goals (Tamaki and Sato 1986)
//! that remembers failures with their heights (Astrachan and Stickel 1992).
//!
//! What is known of a goal changes no proof. It takes of `fits` what the work that it spares took, and nothing below a height at which the goal has failed.

use super::fit::{Instance, Rule, Settled};
use super::proof::Proof;
use super::seeker::{Ending, Seeker};
use crate::added::*;
use crate::no::Res;
use crate::written::How;
use antt_values::limit::narrow;
use antt_values::{Cx, Map, Set, Tag, Tm, Val, View};
use std::rc::Rc;

/// The steps in which a goal is written as a term, by which it is known again.
const TO_WRITE: u64 = 20_000;

#[derive(Default)]
pub struct Table {
    places: Vec<Place>,
    goals: Vec<Goal>,
    branches: Vec<Branch>,
    /// By place and head, the one goal that is not written yet. None: they are all in `written`.
    heads: Map<(usize, u64), Option<usize>>,
    written: Map<(usize, Tm), usize>,
    /// by place and the very value
    same: Map<(usize, Val), usize>,
    /// the lists of rules, by place and numbers, for goals to share
    lists: Map<(usize, Vec<usize>), Rc<[Rule]>>,
    /// the places at which searches have begun, by what a fit turns on beside the context
    roots: Vec<(usize, Setting)>,
    /// what the list's arguments in `⦃ ⦄` end in, and the premises of the rules that have fitted a goal
    wanted: Option<Vec<Ending>>,
    /// those rules, by number and type; and the ones that `wanted` has yet to take in
    fitted: (Set<(usize, Val)>, Vec<Rule>),
}

/// How many hypotheses there are; whether there are unknowns, numerals as successors, premises looked up, guesses.
type Setting = (usize, [bool; 4]);

/// A context, and the place from which its last binder was entered.
struct Place {
    cx: Cx,
    outer: Option<usize>,
    /// of the hypothesis that was entered
    end: Option<Ending>,
    /// whether rules are read under binders here; and the place of the same context where it is the other way
    second: (bool, Option<usize>),
}

struct Goal {
    ty: Val,
    place: usize,
    /// by a listed term, the constant path or a hypothesis
    closed: Option<Option<Proof>>,
    /// up to which given it has been held against fields and made facts, and the proof, if the last of them gave one
    beside: (usize, Option<Proof>),
    /// those that may fit, and those that its shape gives, which a search may not be allowed
    rules: Option<Rc<[Rule]>>,
    /// of each rule that has been tried: its branch, if it fits, and what the fit has raised
    fits: Vec<Option<(Option<u32>, Raised)>>,
    /// of a function type: its head form, and the goal under its binder
    inside: Option<Option<(Val, usize)>>,
    failed: Option<Known>,
    /// with the proof's [`Came::cut`]
    proved: Option<(Known, Proof, bool)>,
    rewritten: Option<Rewritten>,
    /// here or below, an argument or level was left open under a binder
    left_open: bool,
}

/// `Met::passed_over`, `Met::listed_twice` and `Rounds::left_open`, as one fit has set them.
type Raised = [bool; 3];

/// What the rounds made of a goal: the branch to what is left, if they changed it.
#[derive(Clone)]
struct Rewritten {
    height: u32,
    asked: Asked,
    branch: Option<usize>,
}

/// Of the premises that the rounds asked for.
#[derive(Clone, Default)]
pub(super) struct Asked {
    /// the least height at which their proofs are found
    needs: u32,
    /// more height may give another answer
    varies: bool,
    /// those that were cut short of a proof
    cut: Vec<usize>,
    /// `cut` does not hold all that more height may change
    must_be_made_again: bool,
}

/// Of a visit that ended by itself: its height, and what it took of `fits`.
#[derive(Clone, Copy)]
struct Known {
    height: u32,
    /// the height has cut something short, so that more may give another answer
    cut: bool,
    fits: u32,
}

/// A rule that fits a goal.
struct Branch {
    fitted: Instance,
    /// if it has unknowns: the branches in which it goes on, each with what it takes of `fits`
    ways: Option<Rc<[(u32, usize)]>>,
    /// what terms at hand have made of it
    settled: Settled,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Came {
    pub proof: Option<Proof>,
    /// a rule fitted where no height was left; not counted beneath a failed premise that is its own goal
    pub cut: bool,
    /// the same, counted there too
    pub varies: bool,
}

impl Came {
    fn add(&mut self, other: Came) {
        self.cut |= other.cut;
        self.varies |= other.varies;
    }
}

/// One visit to a goal.
struct Visit {
    goal: usize,
    /// rules that fit around it are off, so it is another question than the goal as a premise
    apart: bool,
    height: u32,
    /// a premise that is the goal itself has failed; and with no cut, so that the goal fails at once
    again: (bool, bool),
}

/// By which a rule is known again, at its place and inside it.
fn number(rule: &Rule) -> usize {
    match *rule {
        Rule::Fact(n) => n,
        Rule::Hypothesis(level, ..) => !(level as usize),
        Rule::Record => usize::MAX / 2,
        Rule::Congruence => usize::MAX / 2 - 1,
        _ => usize::MAX / 2 - 2,
    }
}

impl Seeker<'_, '_, '_> {
    /// The shallowest proof within `depth`. A failure tells whether the fits ran out (`true`), or the depth (`false`), or neither.
    pub(super) fn deepens(&mut self, goal: Val, depth: u32) -> Res<Result<Proof, Option<bool>>> {
        self.table = std::mem::take(&mut self.rules.search.table);
        let place = self.begins();
        let goal = self.goal_at(place, goal);
        let came = self.rises(goal, depth);
        if self.rules.search.own {
            self.rules.search.table = std::mem::take(&mut self.table);
        }
        came
    }

    /// Forgets what turns on the means or on what is at hand. The place at which the search begins.
    fn begins(&mut self) -> usize {
        let (state, table) = (&self.rules.search, &mut self.table);
        for it in &mut table.goals {
            (it.failed, it.proved, it.rewritten, it.left_open) = (None, None, None, false);
        }
        table.branches.iter_mut().for_each(|it| it.ways = None);
        (table.wanted, table.fitted) = Default::default();
        let (m, second) = (&self.tc.matcher, self.rules.rounds.second);
        let on = [
            state.may.unknowns,
            state.peels,
            m.instances.on,
            m.guesses.on,
        ];
        let setting = (self.hypotheses.len(), on);
        let here = |it: &Place| it.cx == self.cx && it.second.0 == second;
        let known = (table.roots.iter()).find(|it| it.1 == setting && here(&table.places[it.0]));
        known.map(|it| it.0).unwrap_or_else(|| {
            let place = self.place(self.cx, None);
            self.table.roots.push((place, setting));
            place
        })
    }

    fn rises(&mut self, goal: usize, depth: u32) -> Res<Result<Proof, Option<bool>>> {
        for height in 0..=depth {
            let came = self.prove(goal, height, &[])?;
            match came.proof {
                _ if self.rules.spent => return Ok(Err(Some(true))),
                Some(proof) => return Ok(Ok(proof)),
                None if !came.cut => return Ok(Err(None)),
                None => {}
            }
        }
        Ok(Err(Some(false)))
    }

    /// A goal of the context in hand, at a place of its own.
    fn goal_here(&mut self, ty: Val) -> usize {
        let place = self.place(self.cx, None);
        self.goal_at(place, ty)
    }

    fn place(&mut self, cx: Cx, outer: Option<usize>) -> usize {
        let (end, second) = (None, (self.rules.rounds.second, None));
        (self.table.places).push(Place {
            cx,
            outer,
            end,
            second,
        });
        self.table.places.len() - 1
    }

    /// The place for the context in hand, if that is the context of `place`. The rounds may have begun to read under binders since.
    fn place_as(&mut self, place: usize) -> Option<usize> {
        let Place {
            cx, outer, second, ..
        } = self.table.places[place];
        (cx == self.cx).then_some(())?;
        if second.0 == self.rules.rounds.second {
            return Some(place);
        }
        second.1.or_else(|| {
            let other = self.place(cx, outer);
            self.table.places[other].second.1 = Some(place);
            self.table.places[place].second.1 = Some(other);
            Some(other)
        })
    }

    /// A number for the head of a type as it is written.
    fn head_of(&mut self, ty: Val) -> u64 {
        let ty = self.tc.fold(ty);
        let head = self.tc.head_of(ty);
        let [kind, item] = match self.tc.m.view(head) {
            View::Call(d, ..) | View::Rigid(d, ..) => [0, d.0],
            View::Data(d, ..) => [1, d.0],
            View::Record(r, ..) => [2, r.0],
            View::Var(l) => [3, l],
            _ => [4, head.tag() as u32],
        };
        u64::from(kind) << 32 | u64::from(item)
    }

    /// Once a goal was too long to write, no other with its head is written.
    fn key(&mut self, (place, head): (usize, u64), ty: Val) -> Option<(usize, Tm)> {
        (!self.rules.search.too_long.contains(&head)).then_some(())?;
        let (cx, written) = (self.table.places[place].cx, &mut self.rules.kept.written);
        let write = |tc: &mut crate::Tc| written.if_any(tc, cx, (ty, Val::NONE), How::Folded);
        let it = self.tc.to_spare_work(TO_WRITE, write);
        (self.rules.search.too_long).extend(it.is_none().then_some(head));
        Some((place, it??))
    }

    /// The goal that is written so at this place. One is written only when another has its head.
    fn goal_at(&mut self, place: usize, ty: Val) -> usize {
        if let Some(&known) = self.table.same.get(&(place, ty)) {
            return known;
        }
        let it = self.goal_written_as(place, ty);
        self.table.same.insert((place, ty), it);
        it
    }

    fn goal_written_as(&mut self, place: usize, ty: Val) -> usize {
        if !self.table.heads.is_empty() {
            let head = (place, self.head_of(ty));
            if let Some(first) = self.table.heads.get_mut(&head).map(Option::take) {
                if let Some(first) = first {
                    let its = self.table.goals[first].ty;
                    let key = self.key(head, its);
                    self.table.written.extend(key.map(|it| (it, first)));
                }
                let key = self.key(head, ty);
                if let Some(&known) = key.and_then(|it| self.table.written.get(&it)) {
                    return known;
                }
                let next = self.table.goals.len();
                self.table.written.extend(key.map(|it| (it, next)));
            }
        }
        self.tc.m.holds_beside(size_of::<Goal>());
        self.table.goals.push(Goal {
            ty,
            place,
            closed: None,
            beside: (0, None),
            rules: None,
            fits: Vec::new(),
            inside: None,
            failed: None,
            proved: None,
            rewritten: None,
            left_open: false,
        });
        self.table.goals.len() - 1
    }

    fn branch(&mut self, fitted: Instance) -> usize {
        let words = 8 * fitted.filled.len();
        (self.tc.m).holds_beside(size_of::<Branch>() + words * size_of::<Val>());
        let (ways, settled) = Default::default();
        let all = &mut self.table.branches;
        all.push(Branch {
            fitted,
            ways,
            settled,
        });
        all.len() - 1
    }

    /// `around`: the rules that fit the function types from which the goal was entered, each with the place of that type.
    fn prove(&mut self, g: usize, height: u32, around: &[(usize, usize)]) -> Res<Came> {
        self.tc.m.deeper();
        self.tc.spend(1);
        let mut came = Came::default();
        if let closed @ Some(_) = self.closed(g) {
            came.proof = closed;
            return Ok(came);
        }
        let it = &self.table.goals[g];
        self.rules.rounds.left_open |= it.left_open;
        let apart = self.rules.search.may.fits_once && !around.is_empty();
        let (failed, proved) = (it.failed.filter(|_| !apart), it.proved.filter(|_| !apart));
        let holds = |it: &Known| height == it.height || height > it.height && !it.cut;
        // (a side condition searches again below that height)
        let free = |it: &Known| height < it.height && self.rules.search.searches;
        if let Some(known) = failed.filter(|it| free(it) || holds(it)) {
            // (in a search that rewrites, a known failure takes nothing)
            if holds(&known) && !self.rules.rewrites {
                self.rules.counts(known.fits);
            }
            (came.cut, came.varies) = (known.cut, known.cut);
            return Ok(came);
        }
        // (there a proof is gone through again, which takes less than to find it)
        if let Some((known, proof, cut)) = proved.filter(|it| holds(&it.0) && !self.rules.rewrites)
        {
            self.rules.counts(known.fits);
            (came.proof, came.cut, came.varies) = (Some(proof), cut, known.cut);
            return Ok(came);
        }
        let before = self.rules.left.1;
        let open = std::mem::take(&mut self.rules.rounds.left_open);
        came = self.prove_anew(g, height, around)?;
        self.table.goals[g].left_open |= self.rules.rounds.left_open;
        self.rules.rounds.left_open = open || self.table.goals[g].left_open;
        if !self.rules.spent && !apart {
            let fits = before.saturating_sub(self.rules.left.1);
            // (a side condition keeps no failure whose cut was not counted)
            let kept = came.cut || !came.varies || self.rules.search.searches;
            let (it, known) = (&mut self.table.goals[g], |cut| Known { height, cut, fits });
            match came.proof {
                Some(proof) => it.proved = Some((known(came.varies), proof, came.cut)),
                None if kept && it.failed.is_none_or(|it| it.cut) => {
                    it.failed = Some(known(came.cut));
                }
                None => {}
            }
        }
        Ok(came)
    }

    /// The proof of depth 0. Fields and made facts come and go at the end of the givens.
    fn closed(&mut self, g: usize) -> Option<Proof> {
        let Goal {
            ty,
            place,
            closed,
            beside,
            ..
        } = self.table.goals[g];
        let closed = closed.unwrap_or_else(|| {
            let closed = self.closes(ty);
            self.table.goals[g].closed = (!self.rules.spent).then_some(closed);
            if closed.is_none() {
                let head = (place, self.head_of(ty));
                self.table.heads.entry(head).or_insert(Some(g));
            }
            closed
        });
        let all = self.rules.has.givens.len();
        if closed.is_some() || beside.1.is_some() || beside.0 >= all {
            return closed.or(beside.1.filter(|_| beside.0 <= all));
        }
        let found = self.given(beside.0.max(self.listed())..all, ty);
        if !self.rules.spent {
            self.table.goals[g].beside = found.map_or((all, None), |it| (it.0 + 1, Some(it.1)));
        }
        found.map(|it| it.1)
    }

    fn rules_at(&mut self, g: usize) -> Rc<[Rule]> {
        let rules = self.table.goals[g].rules.clone().unwrap_or_else(|| {
            let ty = self.table.goals[g].ty;
            let (mut rules, head) = (self.rules_for(ty), self.tc.m.force(ty));
            match self.tc.m.view(head) {
                View::Record(..) | View::RecTy(..) => rules.push(Rule::Record),
                View::Ext(..) => rules.push(Rule::Congruence),
                _ => {}
            }
            rules.extend((head.tag() != Tag::Pi).then_some(Rule::Rewriting));
            let key = (
                self.table.goals[g].place,
                rules.iter().map(number).collect(),
            );
            let shared = self.table.lists.entry(key).or_insert_with(|| {
                (self.tc.m).holds_beside(rules.len() * (size_of::<Rule>() + size_of::<usize>()));
                rules.into()
            });
            self.table.goals[g].rules.insert(shared.clone()).clone()
        });
        self.rules.search.met.record |= rules.iter().any(|it| matches!(it, Rule::Record));
        rules
    }

    /// The branch of rule `k`, if it fits. What the fit has raised is raised again at each search that comes to it.
    fn fit(&mut self, g: usize, k: usize, rule: &Rule) -> Option<usize> {
        let fits = &mut self.table.goals[g].fits;
        let more = (k + 1).saturating_sub(fits.len());
        fits.extend(std::iter::repeat_n(None, more));
        self.tc.m.holds_beside(more * size_of_val(&fits[k]));
        let (branch, raised) = fits[k].unwrap_or_else(|| {
            let raised = |seeker: &mut Self| {
                let (met, rounds) = (&mut seeker.rules.search.met, &mut seeker.rules.rounds);
                [
                    &mut met.passed_over,
                    &mut met.listed_twice,
                    &mut rounds.left_open,
                ]
                .map(std::mem::take)
            };
            let before = raised(self);
            let fitted = self.fits(rule, self.table.goals[g].ty);
            let it = (fitted.map(|it| narrow(self.branch(it))), raised(self));
            // (a match that was broken off is not kept)
            let whole = self.tc.steps() <= self.rules.breaks_off_at() && !self.rules.spent;
            self.table.goals[g].fits[k] = whole.then_some(it);
            self.raises(before);
            it
        });
        self.raises(raised);
        if raised[2] {
            self.rules.rounds.may_differ(self.rules.rounds.trying);
        }
        if let (Some(_), Rule::Fact(n)) = (branch, rule) {
            self.rules.has.facts[*n].fitted.set(true);
        }
        branch.map(|it| it as usize)
    }

    fn raises(&mut self, [passed_over, listed_twice, left_open]: Raised) {
        self.rules.search.met.passed_over |= passed_over;
        self.rules.search.met.listed_twice |= listed_twice;
        self.rules.rounds.left_open |= left_open;
    }

    fn prove_anew(&mut self, g: usize, height: u32, around: &[(usize, usize)]) -> Res<Came> {
        let (ty, mut came) = (self.table.goals[g].ty, Came::default());
        if !self.rules.search.searches {
            came = self.by_rounds(ty, height)?;
            if came.proof.is_some() {
                return Ok(came);
            }
        }
        let (rules, mut fitted) = (self.rules_at(g), around.to_vec());
        // (to go through a long list is work, also where all is known)
        self.tc.spend(rules.len() as u64 / 16);
        let again = (false, false);
        let mut visit = Visit {
            apart: self.rules.search.may.fits_once && !around.is_empty(),
            goal: g,
            height,
            again,
        };
        for (k, rule) in rules.iter().enumerate() {
            if !self.goes_on() {
                return Ok(came);
            }
            let twice = (around.iter().find(|it| it.0 == number(rule))).map(|it| it.1);
            let may = self.rules.search.may;
            let off = match rule {
                Rule::Record => !may.records,
                Rule::Congruence => !may.congruence,
                Rule::Rewriting => !self.rules.rewrites,
                _ => twice.is_some() && may.fits_once,
            };
            if off {
                continue;
            }
            let its = if let Rule::Rewriting = rule {
                self.rewritten(&mut visit)?
            } else {
                let Some(branch) = self.fit(g, k, rule) else {
                    continue;
                };
                self.rules.search.met.second_fit |= twice.is_some();
                fitted.push((number(rule), self.table.goals[g].place));
                let its = match *rule {
                    Rule::Hypothesis(_, ty, _) => ty,
                    _ => Val::NONE,
                };
                if self.table.fitted.0.insert((number(rule), its)) {
                    self.table.fitted.1.push(rule.clone());
                }
                if height == 0 {
                    (came.cut, came.varies) = (true, true);
                    break;
                }
                if !self.rules.counts(1) {
                    return Ok(came);
                }
                // (the premises of a hypothesis are searched where it fits)
                let twice = twice.filter(|_| matches!(rule, Rule::Fact(_)));
                self.follows(branch, &mut visit, twice)?
            };
            came.add(its);
            if its.proof.is_some() || visit.again.1 {
                came.proof = its.proof;
                came.cut &= !visit.again.1;
                return Ok(came);
            }
        }
        if let Some((pi, inner)) = self.inside(g) {
            let Goal { ty: cod, place, .. } = self.table.goals[inner];
            let (outer, under) = (self.cx, self.table.places[place].cx);
            self.goes_under(under);
            let its = self.prove(inner, height, &fitted)?;
            came.add(its);
            came.proof = self.comes_out(outer, (pi, cod), its.proof);
        }
        if came.proof.is_none() {
            let head = self.tc.m.force(ty);
            self.rules.search.met.path |= matches!(self.tc.m.view(head), View::Ext(..));
        }
        Ok(came)
    }

    /// Rewriting as a rule; its premises take of `fits` when they are asked for. The rounds are made again only where the height tells on the premises of an equation.
    fn rewritten(&mut self, visit: &mut Visit) -> Res<Came> {
        let (g, height) = (visit.goal, visit.height);
        let Goal { ty, place, .. } = self.table.goals[g];
        let mut known = self.table.goals[g].rewritten.clone();
        if let Some(it) = &mut known {
            let (was, asked) = (it.height, &mut it.asked);
            if height >= asked.needs && (height <= was || !asked.varies) {
            } else if height > was && self.fail_again(asked, height - 1)? {
                it.height = height;
            } else {
                known = None;
            }
        }
        let it = match known {
            Some(it) => it,
            None => {
                let own = self.table.places[place].outer.is_none();
                let (fitted, asked) = self.rewrites(ty, (place, height, own))?;
                Rewritten {
                    height,
                    asked,
                    branch: fitted.map(|it| self.branch(it)),
                }
            }
        };
        let state = &mut self.rules.search.rewriting;
        state.ran_out |= self.rules.spent && !self.rules.gave_up && !state.ended;
        let (branch, proof, cut) = (it.branch, None, it.asked.varies);
        self.table.goals[g].rewritten = (!self.rules.spent).then_some(it);
        let mut came = Came {
            proof,
            cut,
            varies: cut,
        };
        match branch {
            Some(_) if height == 0 => (came.cut, came.varies) = (true, true),
            Some(branch) if self.rules.counts(1) => {
                let its = self.follows(branch, visit, None)?;
                came.add(its);
                came.proof = its.proof;
            }
            _ => {}
        }
        Ok(came)
    }

    /// Whether the premises that were cut fail at this height too, so that the rounds would come to the same.
    fn fail_again(&mut self, asked: &mut Asked, height: u32) -> Res<bool> {
        let from = self.tc.cx.depth;
        // (a premise that the rounds ask for has all that was bound since for hypotheses, and this search may have less)
        let entered = self.hypotheses.iter().filter(|it| it.level >= from);
        if asked.must_be_made_again || entered.count() as u32 != self.cx.depth - from {
            return Ok(false);
        }
        for goal in std::mem::take(&mut asked.cut) {
            let second = self.table.places[self.table.goals[goal].place].second.0;
            let was = std::mem::replace(&mut self.rules.rounds.second, second);
            let came = self.for_an_equation(goal, Some(height))?.0;
            self.rules.rounds.second = was;
            if came.proof.is_some() {
                return Ok(false);
            }
            asked.cut.extend(came.varies.then_some(goal));
        }
        asked.varies = !asked.cut.is_empty();
        Ok(true)
    }

    /// A premise of an equation gets its shallowest proof, and the height of that. To know that it fails costs nothing; with no height left for it, it is cut.
    fn for_an_equation(&mut self, goal: usize, height: Option<u32>) -> Res<(Came, u32)> {
        let Goal {
            failed, left_open, ..
        } = self.table.goals[goal];
        self.rules.rounds.left_open |= left_open;
        let fails = |it: &Known| !it.cut || height.is_none_or(|height| height <= it.height);
        let (mut came, known) = (Came::default(), failed.filter(fails));
        match height.filter(|_| known.is_none() && self.rules.counts(1)) {
            Some(height) => {
                for height in 0..=height {
                    came = self.prove(goal, height, &[])?;
                    if came.proof.is_some() {
                        came.varies = false;
                        return Ok((came, height));
                    }
                    if !came.cut || self.rules.spent {
                        break;
                    }
                }
            }
            None => came.cut = known.is_none_or(|it| it.cut),
        }
        came.varies |= came.cut;
        Ok((came, 0))
    }

    /// The same for the rounds at a goal of `place` with this height. The context in hand is that of `place`, or lies inside it.
    pub(super) fn for_the_rounds(
        &mut self,
        ty: Val,
        (place, height): (usize, u32),
        asked: &mut Asked,
    ) -> Res<Option<Proof>> {
        let at = self.place_as(place);
        let goal = match at {
            Some(place) => self.goal_at(place, ty),
            None => self.goal_here(ty),
        };
        let (came, deep) = self.for_an_equation(goal, height.checked_sub(1))?;
        if came.proof.is_some() {
            asked.needs = asked.needs.max(deep + 1);
        }
        asked.varies |= came.varies;
        if came.varies && came.proof.is_none() && at.is_some() {
            asked
                .cut
                .extend((!asked.cut.contains(&goal)).then_some(goal));
        } else {
            asked.must_be_made_again |= came.varies;
        }
        Ok(came.proof)
    }

    fn inside(&mut self, g: usize) -> Option<(Val, usize)> {
        let Goal {
            ty, place, inside, ..
        } = self.table.goals[g];
        inside.unwrap_or_else(|| {
            let made = self.tc.term_pi(ty).map(|(dom, pi)| {
                let (cx, x) = self.tc.m.assume(self.cx, dom);
                let cod = self.tc.m.pi_cod(pi, x);
                let inner = self.place(cx, Some(place));
                (pi, self.goal_at(inner, cod))
            });
            self.table.goals[g].inside = Some(made);
            made
        })
    }

    /// A rule that fits: first its unknowns, then its premises in order. `twice`: the place at which it has fitted a type around the goal.
    fn follows(&mut self, b: usize, visit: &mut Visit, twice: Option<usize>) -> Res<Came> {
        self.tc.m.deeper();
        let mut came = Came::default();
        let mut fitted = self.table.branches[b].fitted.clone();
        if fitted.has_unknowns() {
            let ways = (self.table.branches[b].ways.clone()).unwrap_or_else(|| {
                let mut settled = std::mem::take(&mut self.table.branches[b].settled);
                let ways = self.ways(&fitted, &mut settled).into_iter();
                self.table.branches[b].settled = settled;
                ways.map(|(takes, it)| (takes, self.branch(it))).collect()
            });
            self.table.branches[b].ways = Some(ways.clone());
            for &(takes, way) in ways.iter() {
                if !self.rules.counts(takes) {
                    break;
                }
                let its = self.follows(way, visit, twice)?;
                came.add(its);
                came.proof = its.proof;
                if its.proof.is_some() || visit.again.1 || self.rules.spent {
                    break;
                }
            }
            return Ok(came);
        }
        // (what was looked up holds at later visits, unless types turn on the proofs of premises)
        let (here, lasts) = (self.table.goals[visit.goal].place, !fitted.named);
        loop {
            let next = self.premise(&mut fitted);
            if lasts && !self.rules.spent {
                self.table.branches[b].fitted.learns(&fitted);
            }
            let Some(ty) = next else { break };
            let mut place = self.outermost(here, twice.unwrap_or(here), ty);
            let (itself, its) = loop {
                let (premise, left) = (self.goal_at(place, ty), self.rules.left.1);
                let itself = premise == visit.goal && !visit.apart;
                let its = if itself && visit.again.0 {
                    Came::default()
                } else {
                    self.prove_there(premise, visit.height - 1, here)?
                };
                // (a rule that fitted on the way may want a hypothesis that was left behind)
                let nearer = self.outermost(here, place, ty);
                if nearer == place || self.rules.spent {
                    break (itself, its);
                }
                (place, self.rules.left.1) = (nearer, left);
            };
            came.varies |= its.varies;
            came.cut |= its.cut && (!itself || its.proof.is_some());
            let Some(proof) = its.proof else {
                if itself && !visit.again.0 {
                    visit.again = (true, !its.cut && !self.rules.spent);
                }
                return Ok(came);
            };
            fitted.fill(proof);
        }
        came.proof = self.made(fitted);
        Ok(came)
    }

    /// A premise at its own place, which may lie around `here`. There it costs nothing to know that it fails.
    fn prove_there(&mut self, g: usize, height: u32, here: usize) -> Res<Came> {
        let Goal { place, failed, .. } = self.table.goals[g];
        if place == here {
            return self.prove(g, height, &[]);
        }
        if let Some(known) = failed.filter(|it| height <= it.height || !it.cut) {
            let (cut, varies) = (known.cut, known.cut);
            return Ok(Came {
                proof: None,
                cut,
                varies,
            });
        }
        let cx = self.table.places[place].cx;
        let inner = std::mem::replace(&mut self.cx, cx);
        let first = self.hypotheses.len() - (inner.depth - cx.depth) as usize;
        let entered = self.hypotheses.split_off(first);
        let came = self.prove(g, height, &[])?;
        self.cx = inner;
        self.hypotheses.extend(entered);
        Ok(came)
    }

    /// The outermost place up to `last` at which the premise is the same goal: it names nothing that was entered since, and that can prove nothing.
    fn outermost(&mut self, mut place: usize, last: usize, ty: Val) -> usize {
        while place != last
            && let Place { cx, outer, .. } = self.table.places[place]
            && !(self.rules.kept.written).may_name(self.tc, ty, cx.depth - 1)
            && self.is_idle(place)
        {
            place = outer.expect("it lies inside `last`");
        }
        place
    }

    /// What these arguments of a rule end in.
    fn wanted_of(&mut self, ty: Val, these: &[bool]) -> Vec<Ending> {
        let (args, may) = (self.laid_out(ty), self.rules.search.may);
        let types = (args.args.iter().zip(these)).filter_map(|it| it.0.open().filter(|_| *it.1));
        // (a record that is built, or a path by congruence, may want anything)
        let end = |it: crate::matcher::Var| match self.tc.end_of(it.ty, self.tc.cx.depth) {
            Ending(_, Some([2 | 4, ..])) if may.records => Ending(0, None),
            Ending(paths @ 1.., _) if may.congruence => Ending(paths, None),
            it => it,
        };
        types.map(end).collect()
    }

    /// Whether the hypothesis that was entered at the place can prove no premise of the rules that have fitted so far. The rounds may use any.
    fn is_idle(&mut self, place: usize) -> bool {
        if !self.rules.search.searches || self.rules.rewrites {
            return false;
        }
        let facts = self.rules.has.facts.clone();
        let mut wanted = self.table.wanted.take().unwrap_or_else(|| {
            let looks_up = facts.iter().filter(|it| it.of.in_brackets.contains(&true));
            Vec::from_iter(looks_up.flat_map(|it| self.wanted_of(it.of.whole, &it.of.in_brackets)))
        });
        for rule in std::mem::take(&mut self.table.fitted.1) {
            let (ty, premise) = match rule {
                Rule::Hypothesis(_, ty, premise) => (ty, premise),
                Rule::Fact(n) => (facts[n].of.whole, self.premises_of(&facts[n])),
                _ => continue,
            };
            wanted.extend(self.wanted_of(ty, &premise));
        }
        let Place { cx, end, .. } = self.table.places[place];
        let end = end.unwrap_or_else(|| {
            let ty = self.tc.m.type_at(cx, cx.depth - 1);
            self.tc.end_of(ty, cx.depth)
        });
        self.table.places[place].end = Some(end);
        let idle = !wanted.iter().any(|it| it.may_agree(end));
        self.table.wanted = Some(wanted);
        idle
    }
}
