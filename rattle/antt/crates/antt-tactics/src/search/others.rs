// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The other tactics that `search` asks, and the look for an empty type.

use super::Means;
use super::course::{Call, Ended, Found};
use super::proof::{Head, Making, Proof};
use crate::list::Function;
use crate::matcher::HeldBack;
use crate::no::{Class, Part, Res};
use crate::rules::{Fact, Taken};
use crate::tc::Tc;
use crate::{cc, grind, omega};
use antt_values::{Binder, Sort, Tm, Val, View};

/// The steps of `grind` for each of `fits`.
const FOR_A_FIT: u64 = 2_000;
/// The steps of the look for an empty type.
const FOR_AN_EMPTY_TYPE: u64 = 1_000_000;

/// What the other tactics have come to in a call.
#[derive(Default)]
pub(super) struct Asked {
    /// as `omega::closes` keeps them, for one attempt; a question that was broken off counts in the first
    pub spent: [u64; 2],
    /// how often `omega` was broken off
    broken_off: u32,
    /// one of them has left something out
    pub cut: bool,
    pub grind_ran_on: bool,
    /// `grind` has checked values at which the goal fails
    pub goal_fails: bool,
    /// its later readings, and its last course
    pub more: HeldBack,
    pub last: HeldBack,
    /// it has refused
    pub refused: bool,
}

fn pass(form: &'static str, came_to: Part) -> Part {
    Part::Form(form, vec![("came_to", came_to)])
}

fn is_a_constant(it: &Fact) -> bool {
    it.of.args.is_empty() && it.of.levels.is_empty()
}

fn term_of(tc: &mut Tc, it: &Fact) -> Tm {
    let own = Vec::from_iter(it.of.levels.iter().map(|&p| tc.m.level_param(p)));
    tc.lemma_term(&it.of.lemma, tc.cx.depth, &own)
}

impl Call<'_, '_, '_> {
    /// A proof that another tactic has written.
    fn found(&mut self, term: Tm, uses: Vec<usize>, by: &'static str) -> Found {
        let cx = self.tc.cx;
        let val = self.tc.m.later_in(cx.env, term);
        let head = (Head::Function(term, None), cx.depth);
        (self.hands(val, Making::Applied(head, Vec::new(), uses)), by)
    }

    /// The listed constants that are no listed terms.
    fn constants(&self) -> impl Iterator<Item = &Fact> {
        let is_a_term = |entry| (self.list.givens.iter()).any(|it| it.entry == Some(entry));
        (self.list.facts.iter()).filter(move |it| is_a_constant(it) && !is_a_term(it.of.entry))
    }

    /// The listed statements, for `omega`.
    fn statements(&mut self) -> Vec<(Val, Val)> {
        let mut all = Vec::from_iter(self.list.givens.iter().map(|it| (it.val, it.ty)));
        for it in Vec::from_iter(self.constants().cloned()) {
            let term = term_of(self.tc, &it);
            all.push((self.tc.m.eval_in(self.tc.cx.env, term), it.of.whole));
        }
        all
    }

    /// The listed lemmas, each once and whole.
    fn lemmas(list: &super::List, tc: &mut Tc) -> Vec<Function> {
        let mut all = Vec::from_iter(list.facts.iter().filter(|it| !is_a_constant(it)));
        all.dedup_by(|a, b| a.of.entry == b.of.entry && a.of.lemma == b.of.lemma);
        let function = |it: &Fact| Function {
            term: term_of(tc, it),
            ty: it.of.whole,
            levels: it.of.levels.to_vec(),
            in_brackets: it.of.in_brackets.to_vec(),
        };
        all.into_iter().map(function).collect()
    }

    /// Pushes its pass, if it is asked and finds no proof.
    pub fn asks_omega(&mut self, goal: Val, passes: &mut Vec<Part>) -> Res<Option<Found>> {
        if self.list.arith.is_empty() {
            return Ok(None);
        }
        let (list, listed, from) = (self.list, self.statements(), self.tc.steps());
        let steps = match self.asked.broken_off {
            0 => 2 * omega::SHARE,
            k => omega::SHARE.checked_shr(3 + k).unwrap_or(0),
        };
        let (steps, fits, spent) = (self.share(steps), self.fits.into(), &mut self.asked.spent);
        let came = self.tc.a_later_step(steps, |tc| {
            let lemmas = &mut |tc: &mut Tc| Self::lemmas(list, tc);
            let kit = (&list.arith[..], fits);
            omega::closes(tc, (tc.cx, goal), kit, &listed, lemmas, spent)
        });
        let came_to = match came.transpose()? {
            Some(omega::Closed::Proof(term)) => {
                return Ok(Some(self.found(term, Vec::new(), "Omega")));
            }
            Some(omega::Closed::NotRead) => Part::Word("GoalIsNotRead"),
            Some(omega::Closed::Refused(no)) => {
                self.asked.cut |= no.class == Class::BoundMet;
                Part::Form("Refused", vec![("refusal", Part::No(no))])
            }
            Some(omega::Closed::GaveUp(after)) => {
                self.asked.cut = true;
                Part::Form("GivenUp", vec![("after", Part::Number(after.into()))])
            }
            None => {
                self.asked.cut = true;
                self.asked.broken_off += 1;
                self.asked.spent[0] += self.tc.steps().saturating_sub(from);
                Part::Word("RanToTheCeiling")
            }
        };
        passes.push(pass("Omega", came_to));
        Ok(None)
    }

    /// For a refusal's `@more`: an equation that `omega` does not read, and that no rule among the lemmas takes.
    pub fn flag_advice(&mut self) -> Option<Val> {
        (!self.list.arith.is_empty()).then_some(())?;
        let (listed, lemmas) = (self.statements(), Self::lemmas(self.list, self.tc));
        omega::flag_advice(self.tc, self.tc.cx, &self.list.arith, &listed, lemmas)
    }

    fn may_ask_grind(&self) -> bool {
        !self.list.arith.is_empty() && self.fits > 0
    }

    /// Whether `grind` is asked at the call's own goal right after the search with the fields.
    pub fn grind_is_early(&mut self, goal: Val) -> bool {
        self.may_ask_grind()
            && !self.tc.read_by_others()
            && grind::is_plainly_a_proposition(self.tc, (self.tc.cx, goal), &self.list.arith)
    }

    /// Whether it is asked before the parts of the goal.
    pub fn grind_before_parts(&mut self, goal: Val) -> bool {
        self.may_ask_grind()
            && !(self.tc.read_by_others() || self.tc.stands.named || self.tc.stands.unfoldable)
            && grind::asks_for_no_value(self.tc, (self.tc.cx, goal), &self.list.arith)
    }

    pub fn asks_grind(&mut self, goal: Val, passes: &mut Vec<Part>) -> Res<Option<Found>> {
        if !self.may_ask_grind() {
            return Ok(None);
        }
        let entry = |it: &crate::rules::Unopened| {
            let text = (!it.back).then(|| self.list.listed[it.entry].whole);
            let brackets = it.in_brackets.clone();
            (it.lemma.clone(), brackets, it.ty, it.levels.len(), text)
        };
        let entries = Vec::from_iter(self.list.kept.iter().map(entry));
        let bounds = (
            (FOR_A_FIT * u64::from(self.fits)).min(grind::STEPS),
            self.depth.min(grind::GENERATIONS.into()) as u8,
            self.share(1_000),
        );
        let (cx, lists) = (self.tc.cx, (&self.list.arith[..], &entries[..]));
        let held_back = [&self.asked.more, &self.asked.last];
        match grind::closes(self.tc, (cx, goal), lists, held_back, bounds)? {
            grind::Closed::Proof(term) => return Ok(Some(self.found(term, Vec::new(), "Grind"))),
            grind::Closed::NotRead => {}
            grind::Closed::RanOn => self.asked.grind_ran_on = true,
            grind::Closed::Refused(no) => {
                let checked = ("checked", Part::Flag(no.goal_fails));
                self.asked.refused = true;
                self.asked.cut |= no.class == Class::BoundMet;
                self.asked.goal_fails |= no.goal_fails;
                passes.push(Part::Form(
                    "Grind",
                    vec![("refusal", Part::No(no)), checked],
                ));
            }
        }
        Ok(None)
    }

    pub fn asks_the_closure(&mut self, goal: Val, passes: &mut Vec<Part>) -> Option<Found> {
        let (cx, mut listed) = (self.tc.cx, Vec::new());
        for (k, it) in self.list.givens.iter().enumerate() {
            let is_it = |it: &&crate::rules::Unopened| matches!(it.taken, Taken::Fact { given, .. } if given == Some(k));
            // (its own text keeps the sharing and the `let`s of the entry)
            let term = match self.list.kept.iter().find(is_it) {
                Some(it) => self.tc.lemma_term(&it.lemma, cx.depth, &[]),
                None => self.tc.m.quote_at(cx, it.val, it.ty),
            };
            listed.push((term, it.ty));
        }
        let constants = Vec::from_iter(self.constants().cloned());
        listed.extend((constants.iter()).map(|it| (term_of(self.tc, it), it.of.whole)));
        let came_to = match cc::closes(self.tc, (cx, goal), &listed) {
            cc::Closed::Proof(term, took) => {
                let (terms, names) = took.split_at(self.list.givens.len());
                (constants.iter().zip(names))
                    .for_each(|(it, &took)| it.fitted.update(|it| it || took));
                let uses = (0..terms.len()).filter(|&k| terms[k]).collect();
                return Some(self.found(term, uses, "Closure"));
            }
            cc::Closed::NothingToGoBy => Part::Word("NothingToGoBy"),
            cc::Closed::IllTyped => Part::Word("NoProofIsWellTyped"),
            cc::Closed::Apart { cut_short } => {
                self.asked.cut |= cut_short;
                let cut_short = ("cut_short", Part::Flag(cut_short));
                Part::Form("DoesNotJoinTheSides", vec![cut_short])
            }
        };
        passes.push(pass("Closure", came_to));
        None
    }

    /// The empty types in which what is at hand ends, each once.
    fn empty_types(&mut self) -> Vec<Val> {
        let mut seeker = self.seeker();
        let mut types = Vec::from_iter(seeker.hypotheses.iter().map(|it| (None, it.ty)));
        types.extend((seeker.rules.has.givens.iter().enumerate()).map(|(k, it)| (Some(k), it.ty)));
        types.extend(seeker.rules.has.facts.iter().map(|it| (None, it.proves)));
        let mut all = Vec::new();
        for (given, ty) in types {
            if !seeker.goes_on() {
                break;
            }
            // (what stands beside the list is no rule)
            let beside = given.is_some_and(|k| k >= seeker.listed());
            let end = |seeker: &mut super::seeker::Seeker| {
                let end = seeker
                    .tc
                    .open_some(ty, &[], if beside { 0 } else { usize::MAX })
                    .1;
                Some(seeker.tc.m.force(end))
            };
            let end = match given {
                Some(k) => seeker.looks_at(k, end),
                None => end(&mut seeker),
            };
            if let Some(end) = end
                && let View::Data(d, _, _, args) = seeker.tc.m.view(end)
                && let it = seeker.tc.m.data(d)
                && (args.len(), it.levels, it.cons.len(), it.sorts.len()) == (0, 0, 0, 1)
                && !all.contains(&end)
            {
                all.push(end);
            }
        }
        all
    }

    /// The goal from a proof of an empty type, on so many steps. Else how the look ended, if it was made.
    /// `tries`: the means with which each type is sought, in turn.
    pub fn looks_for_an_empty_type(
        &mut self,
        goal: Val,
        steps: u64,
        tries: &[Means],
    ) -> Res<Result<Found, Option<(Ended, bool)>>> {
        let cx = self.tc.cx;
        let Sort::Kan(level) = self.tc.m.sort_of(cx.depth, goal) else {
            return Ok(Err(None));
        };
        self.gives(Some(steps));
        let mut ended = None;
        for empty in self.empty_types() {
            self.rules.search.met.passed_over = false;
            for &may in tries {
                if may.unknowns && ended.is_some() && !self.rules.search.met.passed_over {
                    continue;
                }
                let strict = Means {
                    strict: true,
                    ..may
                };
                match self.searches(empty, self.depth, strict)? {
                    Ok(proof) => return Ok(Ok(self.absurd(goal, level, (proof, empty)))),
                    Err(Ended::EveryWay) if ended.is_some() => {}
                    Err(it) => ended = Some((it, may.unknowns)),
                }
                if self.rules.gave_up {
                    return Ok(Err(ended));
                }
            }
        }
        let broke_off = self.rules.gave_up.then_some((Ended::BrokeOff, false));
        Ok(Err(ended.or(broke_off)))
    }

    fn absurd(&mut self, goal: Val, level: antt_values::Level, it: (Proof, Val)) -> Found {
        let (cx, tc) = (self.tc.cx, &mut *self.tc);
        let View::Data(d, sort, ..) = tc.m.view(it.1) else {
            unreachable!("an empty type")
        };
        let goal = tc.m.quote(cx, goal);
        let (levels, family, blank) = (tc.m.levels(&[level]), tc.m.shift(goal, 1), tc.m.name("_"));
        let motive = tc.m.out().lam(blank, Binder::Term, family);
        let elim = tc.m.elim_node(d, sort, levels);
        let term = tc.app(elim, &[motive]);
        let function = tc.m.eval_in(cx.env, term);
        let val = tc.m.app(function, it.0.val);
        let head = (Head::Function(term, None), cx.depth);
        let made = Making::Applied(head, vec![it], Vec::new());
        (self.hands(val, made), "AnEmptyType")
    }

    /// With the fields and the made facts that are at hand. `Err`: how it ended, and whether that search had unknowns.
    pub fn by_an_empty_type(
        &mut self,
        goal: Val,
        passes: &mut Vec<Part>,
    ) -> Res<Result<Found, Option<(Ended, bool)>>> {
        let (steps, plain) = (self.share(FOR_AN_EMPTY_TYPE), Means::default());
        let unknowns = Means {
            unknowns: true,
            ..plain
        };
        let came = self.looks_for_an_empty_type(goal, steps, &[plain, unknowns])?;
        if let Err(Some((ended, _))) = came {
            passes.push(Part::Form(
                "AnEmptyType",
                vec![("ended", ended.part(steps))],
            ));
        }
        Ok(came)
    }
}
