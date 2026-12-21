// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What was tried, and the refusal that tells it.

use super::course::{AtHand, Call, Ended, SHARE};
use super::fit::{A_WAY, Instance, Rule};
use super::seeker::Ending;
use super::{Means, shapes};
use crate::added::*;
use crate::fields;
use crate::lemma::Lemma;
use crate::no::{Class, Fields, No, Part};
use antt_tree::finding::Kind;
use antt_values::{Name, Tag, Val};

/// How many lemmas that end as the goal does are named.
const ALIKE: usize = 3;

/// Why not every way was tried.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Bound {
    Depth,
    /// `fits`; whether a search with unknowns has ended by itself
    Count(bool),
    /// something was cut short
    Later,
    /// `grind` ran on
    Grind,
}

impl Bound {
    pub fn of(ended: Ended, unknowns: bool) -> Option<Bound> {
        match ended {
            Ended::Depth => Some(Bound::Depth),
            Ended::Fits => Some(Bound::Count(unknowns)),
            Ended::EveryWay | Ended::BrokeOff => None,
        }
    }

    /// As a finding's `Met`.
    fn part(self) -> Part {
        match self {
            Bound::Depth => Part::Word("Depth"),
            Bound::Count(unknowns) => {
                let way = unknowns.then_some(Part::Number(A_WAY.into()));
                Part::Form("Count", vec![("a_way_takes", way.unwrap_or(Part::Absent))])
            }
            Bound::Later => Part::Word("OfALaterSearch"),
            Bound::Grind => Part::Word("ByGrind"),
        }
    }
}

/// The first part that has no proof, by the fields that lead to it: its type and what is told of it; or the steps that were spent before it.
#[derive(Clone)]
pub(super) struct Left {
    pub path: Vec<Name>,
    came: Result<(Val, Fields), u64>,
}

impl Left {
    pub fn new(came: Result<(Val, Fields), u64>) -> Left {
        let path = Vec::new();
        Left { path, came }
    }
}

/// What the means at a goal have come to.
#[derive(Default)]
pub(super) struct Tried {
    pub passes: Vec<Part>,
    /// of the last search that ended by itself at a bound
    pub bound: Option<Bound>,
    /// the bound is told, and the refusal is still of the class "nothing found"
    pub bound_of_a_guess: bool,
    /// something broke off, was cut short or was left out
    pub cut_short: bool,
    /// a search with unknowns has ended by itself
    kept_unknowns: bool,
    /// the search under binders ran out at the call's own goal, with a rule fitted whole and inside
    pub second_fit_ran_out: bool,
    /// the fits ran out while a hypothesis that is listed bare counted twice
    pub counted_twice: bool,
    /// a guess was held back
    pub beside: bool,
    pub grind_refused: bool,
    pub grind_ran_on: bool,
    /// `grind` was asked after the parts
    pub asked_last: bool,
    /// the means of the last search that ran to its end
    pub has: Means,
    pub at_hand: AtHand,
    pub reads_under_binders: bool,
    /// the place of the pass that rewrites, and its end
    pub rewrote: Option<(usize, Ended)>,
    /// the equations have changed the goal
    pub rewriting_fits: bool,
    pub records_broke_off: bool,
    pub ran_to_the_end: bool,
    /// the parts may be searched for
    pub goes_on: bool,
    pub fields_left: Vec<Name>,
    pub left: Option<Left>,
    /// the goal as the last try has read it
    pub written_out: Option<Val>,
}

impl Tried {
    /// A search has ended so.
    pub fn notes(&mut self, ended: Ended, unknowns: bool) -> Ended {
        self.kept_unknowns |= unknowns && ended != Ended::BrokeOff;
        self.bound = match Bound::of(ended, unknowns).or(self.bound) {
            Some(Bound::Count(_)) => Some(Bound::Count(self.kept_unknowns)),
            it => it,
        };
        self.cut_short |= ended == Ended::BrokeOff;
        ended
    }

    pub fn met(&self) -> Option<Bound> {
        let grind = (self.grind_ran_on && !self.grind_refused).then_some(Bound::Grind);
        (grind.or(self.bound)).or(self.cut_short.then_some(Bound::Later))
    }

    /// What the refusal of the whole keeps of a part's.
    pub fn of_a_part(&self) -> Fields {
        let came_to = |form| {
            let its = |it: &Part| match it {
                Part::Form(name, fields) if *name == form => Some(fields.first()?.1.clone()),
                _ => None,
            };
            self.passes.iter().find_map(its).unwrap_or(Part::Absent)
        };
        vec![
            ("met", self.met().map_or(Part::Absent, Bound::part)),
            ("by_omega", came_to("Omega")),
            ("by_the_closure", came_to("Closure")),
        ]
    }
}

impl Call<'_, '_, '_> {
    /// What a call that breaks off from here on was deciding, and what it had come to.
    pub fn doing(&mut self, code: &'static str, goal: Val, tried: &Tried) {
        let found = Part::No(self.refusal(goal, tried));
        self.tc.doing = Part::Form(code, vec![("found", found)]);
    }

    fn entries(&self, mut which: impl FnMut(usize) -> bool) -> Vec<Part> {
        let all = self.list.listed.iter().enumerate();
        all.filter(|it| which(it.0)).map(|it| it.1.part()).collect()
    }

    /// As far as it needs no work that takes long.
    pub fn refusal(&mut self, goal: Val, tried: &Tried) -> Box<No> {
        let (cx, list, mut passes) = (self.tc.cx, self.list, tried.passes.clone());
        let left_out = self
            .rules
            .search
            .left_out
            .and_then(|it| list.listed.get(it));
        if let Some(lemma) = left_out {
            let forward = |it: &Part| matches!(it, Part::Form("Forward", _));
            let at = passes
                .iter()
                .position(forward)
                .map_or(passes.len(), |it| it + 1);
            passes.insert(
                at,
                Part::Form("AFactLeftOut", vec![("lemma", lemma.part())]),
            );
        }
        let mut last = goal;
        if let Some(left) = &tried.left {
            let path = Part::List(left.path.iter().map(|&it| Part::label(it)).collect());
            let came_to = match &left.came {
                Ok((part, told)) => {
                    last = *part;
                    let it = [("path", path), ("part", Part::says(cx, *part))];
                    Part::Form("Left", [&it[..], told].concat())
                }
                Err(steps) => {
                    let after = ("after", Part::Number((*steps).into()));
                    Part::Form("BrokeOff", vec![after, ("before", path)])
                }
            };
            let grind = |it: &Part| matches!(it, Part::Form("Grind", _));
            let at =
                passes.len() - usize::from(tried.asked_last && passes.last().is_some_and(grind));
            passes.insert(at, Part::Form("ItsParts", vec![("came_to", came_to)]));
        }
        let mut settled = vec![None; list.listed.len()];
        for it in list.facts.iter().map(|it| &it.of) {
            let by_a_term = it.settled.iter().chain(&it.proposed).any(Option::is_some);
            *settled[it.entry].get_or_insert(true) &= by_a_term;
        }
        let bare = |it: &crate::rules::Unopened| !matches!(it.lemma, Lemma::Term(_));
        let entered = [goal, last]
            .map(|it| self.tc.fold(it).tag() == Tag::Pi && self.tc.term_pi(it).is_some());
        let head = self.tc.m.force(last);
        let shut = fields::declared_record(self.tc.m, head).and_then(|r| fields::shut(self.tc, r));
        let labels = tried.fields_left.iter().map(|&it| Part::label(it));
        let searched = vec![
            ("goal", Part::says(cx, goal)),
            ("depth", Part::Number(self.depth.into())),
            ("fits", Part::Number(self.fits.into())),
            ("has_a_list", Part::Flag(self.has_a_list)),
            (
                "at_listed_terms",
                Part::List(self.entries(|k| settled[k] == Some(true))),
            ),
            ("fields_left_unproved", Part::List(labels.collect())),
            ("lists_a_bare_name", Part::Flag(list.kept.iter().any(bare))),
            ("entered_the_goal", Part::Flag(entered.contains(&true))),
            ("shut", shut.unwrap_or(Part::Absent)),
            ("passes", Part::List(passes)),
        ];
        let met = tried.met().or(left_out.map(|_| Bound::Later));
        let (class, code) = match met {
            None => (Class::NothingFound, "search-no-proof"),
            Some(_) => (Class::BoundMet, "search-no-proof-within-its-bounds"),
        };
        let mut no = No::new(Kind::NoProofFound, class, code, self.tc.at);
        if let Some(met) = met {
            no = no.with("met", met.part());
        }
        if tried.bound_of_a_guess {
            no.class = Class::NothingFound;
        }
        no.goal_fails = self.asked.goal_fails;
        let no = no.with("searched", Part::Form("@searched", searched));
        no.with("@vain", Part::says(cx, last))
    }

    /// The rules that fit the goal whole, as `Fitting`s of a finding.
    pub fn fitting(&mut self, goal: Val, tried: &Tried, unknowns: bool) -> Vec<Part> {
        let (met, may, list, share) = (
            self.rules.search.met,
            self.rules.search.may,
            self.list,
            self.share(SHARE),
        );
        let fitted = Vec::from_iter(list.facts.iter().map(|it| it.fitted.get()));
        self.as_it_was_tried(tried);
        self.puts(AtHand::Listed);
        self.rules.rewrites = false;
        self.rules.search.may.unknowns |= unknowns;
        self.gives(Some(share));
        let (mut seeker, mut all, mut told) = (self.seeker(), Vec::new(), Vec::new());
        for rule in seeker.rules_for(goal) {
            if !seeker.goes_on() {
                break;
            }
            let Some(fitted) = (seeker.fits(&rule, goal)).filter(Instance::ends_in_the_goal) else {
                continue;
            };
            let cx = seeker.cx;
            match rule {
                Rule::Hypothesis(level, ..) => {
                    let shown = Part::Tm(cx, seeker.tc.var(cx, level));
                    all.push(Part::Form("Hypothesis", vec![("shown", shown)]));
                }
                Rule::Fact(n) if !told.contains(&list.facts[n].of.entry) => {
                    let of = &list.facts[n].of;
                    told.push(of.entry);
                    let shown = (fitted.function()).filter(|_| !matches!(of.lemma, Lemma::Con(_)));
                    let shown = shown.map_or(Part::Absent, |it| Part::Tm(cx, it));
                    let entry = ("entry", list.listed[of.entry].part());
                    all.push(Part::Form("Lemma", vec![entry, ("shown", shown)]));
                }
                _ => {}
            }
        }
        (list.facts.iter().zip(fitted)).for_each(|(it, was)| it.fitted.set(was));
        (self.rules.search.met, self.rules.search.may) = (met, may);
        self.rules.rounds.second = false;
        self.puts(AtHand::Fields);
        all
    }

    /// The lemmas that take arguments and end in the goal's relation, if they are few.
    fn end_alike(&mut self, goal: Val) -> Vec<Part> {
        let (list, depth) = (self.list, self.tc.cx.depth);
        let its = self.tc.end_of(goal, depth);
        let whole = self.tc.term_pi(goal).is_none();
        if !whole || its.0 > 0 || matches!(its.1, None | Some(Ending::RECORD | Ending::UNIVERSE)) {
            return Vec::new();
        }
        let facts = list.facts.iter().map(|it| (Some(it.of.entry), it.of.whole));
        let mut alike = vec![false; list.listed.len()];
        for (entry, ty) in facts.chain(list.givens.iter().map(|it| (it.entry, it.ty))) {
            if let Some(k) = entry.filter(|&k| !alike[k]) {
                alike[k] = self.tc.term_pi(ty).is_some() && self.tc.end_of(ty, depth) == its;
            }
        }
        let few = Some(self.entries(|k| alike[k])).filter(|it| it.len() <= ALIKE);
        few.unwrap_or_default()
    }

    /// The refusal, with what fits the goal if advice is sought.
    pub fn refusal_with_advice(&mut self, goal: Val, tried: &Tried) -> Box<No> {
        self.notes_of_rewriting(true);
        let mut no = self.refusal(goal, tried);
        if tried.beside {
            no = no.with("@beside", Part::Word("AGuessWasHeldBack"));
        }
        self.tc.has_refused(&no);
        if !self.tc.advises() {
            return no;
        }
        let (marks, cx) = (self.tc.marks(), self.tc.cx);
        let mut fitting = self.fitting(goal, tried, false);
        if let Some(goal) = tried.written_out.filter(|_| fitting.is_empty()) {
            let reads_under_binders = true;
            let tried = Tried {
                reads_under_binders,
                ..Tried::default()
            };
            fitting = self.fitting(goal, &tried, false);
        }
        let head = self.tc.m.force(goal);
        let built = tried.has.records && shapes::constructor(self.tc, cx, head).is_some();
        fitting.extend(built.then_some(Part::Word("TheGoalsConstructor")));
        let congruent = tried.has.congruence && self.seeker().congruence(goal).is_some();
        fitting.extend(congruent.then_some(Part::Word("TheConstructorsCongruence")));
        fitting.extend((tried.rewriting_fits).then_some(Part::Word("Rewriting")));
        let alike = fitting.is_empty().then(|| self.end_alike(goal));
        if let Some((_, Part::Form(_, searched))) =
            no.fields.iter_mut().find(|it| it.0 == "searched")
        {
            searched.push(("fitting", Part::List(fitting)));
            searched.push(("end_alike", Part::List(alike.unwrap_or_default())));
        }
        if (self.list.facts.iter()).any(|it| it.of.in_brackets.contains(&true)) {
            no = no.with("@more", Part::Word("search-looks-up"));
        }
        let refused = |it: &Part| match it {
            Part::Form("Omega", it) => matches!(it[..], [(_, Part::Form("Refused", _))]),
            _ => false,
        };
        if tried.passes.iter().any(refused)
            && let Some(equation) = self.flag_advice()
        {
            let equation = Part::Clipped(Part::Val(cx, equation).into(), 4_000);
            let it = vec![("equation", equation)];
            no = no.with("@more", Part::Form("omega-reads-no-flag", it));
        }
        self.tc.put_back(marks);
        no
    }
}
