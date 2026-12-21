// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of the means at a goal: a call that a cheap one proves pays for nothing later.

use super::forward::{Walked, Yielded};
use super::proof::{Beside, By, Head, Making, Proof};
use super::seeker::Seeker;
use super::words::{Bound, Tried};
use super::{List, Means, Met, OPTIONS, determined};
use crate::fields::Cut;
use crate::list::Is;
use crate::no::{Fields, No, Part};
use crate::rules::{Given as Term, Rules, quoted};
use crate::{Given, Made, Res, Tc};
use antt_tree::looks::ForATest;
use antt_values::{Map, Node, Tm, Val};

/// The steps that each search has, beginning with the one that has the fields.
pub(super) const SHARE: u64 = 1_000_000;
/// The same for building records and for going forward, at a part that is soon split further.
const SHORT: u64 = 10_000;
/// How many facts are made forward, at most.
const FACTS: u64 = 64;

/// A call of `search`. `rules` and `kept` are those of the attempt under way.
pub(super) struct Call<'c, 'a, 'h> {
    pub tc: &'c mut Tc<'a, 'h>,
    pub list: &'c List,
    pub rules: Rules,
    pub depth: u32,
    pub fits: u32,
    pub parts: u32,
    pub has_a_list: bool,
    pub asked: super::others::Asked,
    pub kept: Kept,
    /// the steps that the parts may take, and the count, without `omega`'s, at which the first began
    pub parts_have: (u64, Option<u64>),
}

/// What the goals of one attempt share.
#[derive(Default)]
pub(super) struct Kept {
    /// the step at which the attempt began, plus the steps of `grind` since
    pub began: u64,
    fields: Option<Walked>,
    yielded: Option<Yielded>,
    /// the fields and made facts that are not at hand
    aside: Vec<(Term, Beside)>,
}

/// How a search ended that found no proof.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Ended {
    EveryWay,
    Depth,
    Fits,
    BrokeOff,
}

impl Ended {
    /// As a finding's `Ended`.
    pub fn part(self, share: u64) -> Part {
        match self {
            Ended::BrokeOff => Part::Form("BrokeOff", vec![("after", Part::Number(share.into()))]),
            _ => Part::Word("FoundNothing"),
        }
    }
}

/// A proof, and the means that gave it, as the note on it says: `Omega`, `Grind`, `Closure`, `AnEmptyType`, `ItsParts`, or none.
pub(super) type Found = (Proof, &'static str);

/// What ends the course at a goal before its last means.
pub(super) enum Done {
    Found(Found),
    Refused(Box<No>),
}

impl From<Box<No>> for Done {
    fn from(no: Box<No>) -> Done {
        Done::Refused(no)
    }
}

/// `Ok`: there is no proof yet.
pub(super) type GoesOn<T = ()> = Result<T, Done>;

/// Whose goal it is.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Of {
    TheCall,
    APart {
        /// how many levels of parts are left to it
        levels: u32,
        /// by itself, before it was searched for as a part
        had_a_proof: bool,
        /// it or a part around it had one, so the steps of the parts do not bind it
        free: bool,
    },
}

/// How far the givens go: each takes in those before it.
#[derive(Clone, Copy, PartialEq, Default)]
pub(super) enum AtHand {
    #[default]
    Listed,
    Fields,
    Facts,
}

impl<'a, 'h> Call<'_, 'a, 'h> {
    pub fn seeker(&mut self) -> Seeker<'_, 'a, 'h> {
        let cx = self.tc.cx;
        Seeker::new(self.tc, &mut self.rules, cx)
    }

    /// For an attempt of its own.
    pub fn fresh_rules(&self) -> Rules {
        let mut rules = self.list.rules();
        (rules.search.own, rules.search.listed) = (true, self.list.givens.len());
        rules.late = Some(Default::default());
        rules
    }

    /// A share of steps or a count, lowered in proportion to `fits` below 1,000, to a tenth at most.
    pub fn share(&self, of: u64) -> u64 {
        of * u64::from(self.fits).clamp(100, 1_000) / 1_000
    }

    /// From now on a search breaks off after so many steps.
    pub fn gives(&mut self, steps: Option<u64>) {
        self.rules.give_up_at = steps.map_or(u64::MAX / 2, |it| self.tc.steps() + it);
        (self.rules.gave_up, self.rules.spent) = (false, false);
    }

    /// One search, with all of `fits`, until the step that `gives` has set.
    pub fn searches(&mut self, goal: Val, depth: u32, may: Means) -> Res<Result<Proof, Ended>> {
        (self.rules.left, self.rules.spent) = ((depth, self.fits), false);
        self.rules.search.may = may;
        let came = self.seeker().deepens(goal, depth)?;
        if self.rules.rewrites {
            self.has_rewritten(came.is_ok());
        }
        Ok(came.map_err(|bound| self.ended(bound)))
    }

    /// `bound` is as `Seeker::deepens` tells it.
    pub fn ended(&self, bound: Option<bool>) -> Ended {
        match bound {
            _ if self.rules.gave_up => Ended::BrokeOff,
            Some(true) => Ended::Fits,
            Some(false) => Ended::Depth,
            None => Ended::EveryWay,
        }
    }

    /// Leaves so much among the givens, and puts the other fields and made facts aside.
    pub fn puts(&mut self, it: AtHand) {
        self.rules
            .puts_at_hand(std::mem::take(&mut self.kept.aside));
        let fields = self.kept.fields.as_ref().map_or(0, |it| it.tried);
        match it {
            AtHand::Listed => self.kept.aside = self.rules.takes_back_from(0),
            AtHand::Fields => self.kept.aside = self.rules.takes_back_from(fields),
            AtHand::Facts => {}
        }
    }

    /// A bound of 0 lets no lemma be applied.
    pub fn applies_rules(&self) -> bool {
        self.depth > 0 && self.fits > 0
    }

    /// All that is tried before the later searches, on `self.rules` as they are handed in.
    pub fn attempt(&mut self, goal: Val) -> Res<Result<Found, Tried>> {
        let began = self.tc.steps();
        self.kept = Kept::default();
        self.kept.began = began;
        let came = self.whole_or_by_parts(goal, Of::TheCall)?;
        self.puts(AtHand::Facts);
        Ok(came)
    }

    /// Takes over what the tactic that was asked has come to.
    fn asked(&mut self, tried: &mut Tried, found: Option<Found>) -> GoesOn {
        tried.cut_short |= std::mem::take(&mut self.asked.cut);
        tried.grind_ran_on |= std::mem::take(&mut self.asked.grind_ran_on);
        found.map_or(Ok(()), |it| Err(Done::Found(it)))
    }

    pub fn asks_grind_for(&mut self, goal: Val, tried: &mut Tried) -> GoesOn {
        let told = tried.passes.len();
        // (at `fits 0` it is not asked, and that is a bound to tell)
        if self.fits == 0 && !self.list.arith.is_empty() && tried.met().is_none() {
            tried.bound = Some(Bound::Count(false));
        }
        let from = self.tc.steps();
        let found = self.asks_grind(goal, &mut tried.passes)?;
        self.kept.began += self.tc.steps().saturating_sub(from);
        tried.grind_refused = tried.passes.len() > told;
        self.asked(tried, found)
    }

    /// A search of the goal's course, until the step that `gives` has set. It notes its bound.
    fn tries(&mut self, goal: Val, may: Means, tried: &mut Tried) -> GoesOn<Ended> {
        let came = self.searches(goal, self.depth, may)?;
        let ended = came.map_or_else(Ok, |proof| Err(Done::Found((proof, ""))))?;
        tried.counted_twice |= ended == Ended::Fits && self.rules.search.met.listed_twice;
        Ok(tried.notes(ended, may.unknowns))
    }

    /// The same, told as the pass `name`, which had `share`.
    fn passes(
        &mut self,
        (name, share): (&'static str, u64),
        goal: Val,
        may: Means,
        tried: &mut Tried,
    ) -> GoesOn<Ended> {
        let ended = self.tries(goal, may, tried)?;
        (tried.passes).push(Part::Form(name, vec![("ended", ended.part(share))]));
        Ok(ended)
    }

    /// The means at a goal, in order, up to rewriting.
    pub fn means(&mut self, goal: Val, of: Of, tried: &mut Tried) -> GoesOn {
        let Some(broke_off) = self.first_means(goal, of == Of::TheCall, tried)? else {
            return Ok(());
        };
        let short = !broke_off
            && matches!(
                of,
                Of::APart {
                    levels: 1..,
                    had_a_proof: false,
                    ..
                }
            )
            && self.has_parts(goal)
            && self.fitting(goal, tried, true).is_empty();
        let share = self.share(if short { SHORT } else { SHARE });
        let mut has = Means {
            unknowns: true,
            ..Means::default()
        };
        if self.rules.search.met.record {
            let for_a_test = self.tc.looks.for_a_test(ForATest::StepsForRecords);
            self.gives(Some(for_a_test.unwrap_or(share)));
            has.records = true;
            let ended = self.passes(("BuildingRecords", share), goal, has, tried)?;
            tried.records_broke_off = ended == Ended::BrokeOff;
            has.records = !tried.records_broke_off;
            tried.has = has;
        }
        tried.at_hand = AtHand::Fields;
        let forward = self.applies_rules() && (short || !tried.records_broke_off);
        let broke_off = forward && self.goes_forward(goal, (has, share), tried)? || broke_off;
        if broke_off || tried.records_broke_off || short {
            tried.cut_short = true;
            tried.goes_on = short || tried.records_broke_off;
            tried.has.records &= !short;
            return Ok(());
        }
        (has.records, has.any_premise) = (true, true);
        for (name, congruence) in [("EveryPremise", false), ("Congruence", true)] {
            has.congruence = congruence;
            let wanted = match congruence {
                true => self.rules.search.met.path,
                false => self.rules.search.met.later_premises,
            };
            if wanted && self.applies_rules() {
                self.gives(Some(share));
                if self.passes((name, share), goal, has, tried)? == Ended::BrokeOff {
                    return Ok(());
                }
                tried.has = has;
            }
        }
        self.gives(Some(share));
        if self.begins_to_rewrite() {
            let ended = self.tries(goal, has, tried)?;
            tried.cut_short |= self.a_rewriting_was_stopped();
            if let Some(proof) = self.rewrites_by_eta_too(goal, has, share)? {
                return Err(Done::Found((proof, "")));
            }
            self.rules.rewrites = false;
            tried.rewriting_fits = self.rewrote_the_goal();
            tried.rewrote = Some((tried.passes.len(), ended));
            tried.passes.push(self.rewriting_pass(ended, share));
            if ended == Ended::BrokeOff {
                return Ok(());
            }
            tried.has = has;
        }
        (tried.ran_to_the_end, tried.goes_on) = (true, true);
        Ok(())
    }

    /// The means up to fields and unknowns together. Whether the search under binders has broken off; none if one with the fields has.
    fn first_means(&mut self, goal: Val, own: bool, tried: &mut Tried) -> GoesOn<Option<bool>> {
        let (share, plain) = (self.share(SHARE), Means::default());
        let unknowns = Means {
            unknowns: true,
            ..plain
        };
        // (what `refl` could settle is asked for at the end of the attempt)
        let refl = self.rules.search.met.refl;
        self.rules.search.met = Met {
            refl,
            ..Met::default()
        };
        (self.rules.rounds.left_open, self.rules.rounds.second) = (false, false);
        self.rules.rewrites = false;
        self.puts(AtHand::Listed);
        self.gives(None);
        self.tries(goal, plain, tried)?;
        if self.rules.search.met.passed_over {
            self.tries(goal, unknowns, tried)?;
            tried.passes.push(Part::Word("WithUnknowns"));
        }
        let found = self.asks_omega(goal, &mut tried.passes)?;
        self.asked(tried, found)?;
        self.gives(Some(share));
        if self.kept.fields.is_none() {
            self.kept.fields = Some(self.seeker().lays_out_fields());
        }
        self.puts(AtHand::Fields);
        let any_field = self.kept.fields.as_ref().is_some_and(|it| it.tried > 0);
        let mut with_fields = any_field && self.tries(goal, plain, tried)? == Ended::BrokeOff;
        let (at, told) = (tried.passes.len(), self.with_fields(tried, with_fields));
        tried.passes.push(told);
        if own && self.grind_is_early(goal) {
            self.asks_grind_for(goal, tried)?;
        }
        let mut under_binders = false;
        if self.rules.rounds.left_open {
            self.puts(AtHand::Listed);
            self.gives(Some(share));
            self.rules.rounds.second = true;
            let ended = self.passes(("UnderBinders", share), goal, plain, tried)?;
            self.rules.rounds.second = false;
            under_binders = ended == Ended::BrokeOff;
            tried.second_fit_ran_out =
                own && self.rules.search.met.second_fit && (under_binders || ended == Ended::Fits);
            tried.reads_under_binders = !under_binders;
            self.puts(AtHand::Fields);
        }
        tried.has.unknowns = self.rules.search.met.passed_over;
        if any_field && !with_fields && self.rules.search.met.passed_over {
            self.gives(Some(share));
            with_fields = self.tries(goal, unknowns, tried)? == Ended::BrokeOff;
            tried.passes[at] = self.with_fields(tried, with_fields);
            tried.passes.push(Part::Word("WithFieldsAndUnknowns"));
        }
        Ok((!with_fields).then_some(under_binders))
    }

    /// Facts are made forward, and a search is made with them, on one share. Whether it has broken off.
    fn goes_forward(
        &mut self,
        goal: Val,
        (has, share): (Means, u64),
        tried: &mut Tried,
    ) -> GoesOn<bool> {
        self.gives(Some(share));
        let (yielded, stopped) = self.kept.yielded.unwrap_or_else(|| {
            let (depth, most) = (self.depth, self.share(FACTS) as usize);
            self.seeker().runs_forward(depth, most)
        });
        match stopped {
            Some("Depth") if tried.met().is_none() => tried.bound = Some(Bound::Depth),
            Some("Depth") | None => {}
            Some(_) => tried.cut_short = true,
        }
        self.kept.yielded = (stopped != Some("Steps")).then_some((yielded, stopped));
        self.puts(AtHand::Facts);
        // (a lemma that has yielded a fact has served, at each part)
        let made = &self.rules.search.beside;
        let yields = |it: &&crate::rules::Fact| made.iter().any(|b| b.made_by == Some(it.of.entry));
        (self.rules.has.facts.iter().filter(yields)).for_each(|it| it.fitted.set(true));
        let ended = (yielded > 0).then(|| self.tries(goal, has, tried));
        let ended = ended.transpose()?;
        let told: Fields = vec![
            ("yielded", Part::Number(yielded as i128)),
            ("ended", ended.map_or(Part::Absent, |it| it.part(share))),
            ("walk_stopped_at", stopped.map_or(Part::Absent, Part::Word)),
        ];
        tried.passes.push(Part::Form("Forward", told));
        let broke_off = ended == Some(Ended::BrokeOff);
        if broke_off {
            self.puts(AtHand::Fields);
        } else {
            tried.at_hand = AtHand::Facts;
            tried.has.unknowns |= yielded > 0;
        }
        // (a walk that ran out of steps is made anew at the next goal, and the table knows givens by their places)
        if self.kept.yielded.is_none() {
            self.kept.aside.clear();
            self.rules.search.table = Default::default();
        }
        Ok(broke_off)
    }

    /// The closure, and at the call's own goal a proof of an empty type.
    pub fn last_means(&mut self, goal: Val, own: bool, tried: &mut Tried) -> GoesOn {
        self.puts(tried.at_hand);
        let was = self.tc.doing.clone();
        if own {
            self.doing("search-asks-the-closure", goal, tried);
        }
        let found = self.asks_the_closure(goal, &mut tried.passes);
        self.asked(tried, found)?;
        if own {
            self.doing("search-looks-for-an-empty-type", goal, tried);
            let came = self.by_an_empty_type(goal, &mut tried.passes)?;
            match came.map_or_else(Ok, |it| Err(Done::Found(it)))? {
                Some((Ended::BrokeOff, _)) => (tried.cut_short, tried.goes_on) = (true, false),
                Some((ended, unknowns)) if tried.bound.is_none() => {
                    tried.notes(ended, unknowns);
                }
                _ => {}
            }
        }
        self.tc.doing = was;
        Ok(())
    }

    /// The pass with the fields, for a refusal.
    fn with_fields(&self, tried: &mut Tried, broke_off: bool) -> Part {
        let (cx, it) = (self.tc.cx, self.kept.fields.as_ref().expect("walked"));
        tried.cut_short |= it.missed.cut != Cut::No;
        let after = broke_off.then(|| Part::Number(self.share(SHARE).into()));
        let a_function = (it.a_function.filter(|_| !broke_off)).map(|it| Part::Val(cx, it));
        let mut missed = it.missed.clone();
        // (the walk has spent the search's steps, and that is told once)
        if broke_off && missed.cut == Cut::Steps {
            missed.cut = Cut::No;
        }
        let told = vec![
            ("tried", Part::Number(it.tried as i128)),
            ("broke_off_after", after.unwrap_or(Part::Absent)),
            ("a_function", a_function.unwrap_or(Part::Absent)),
            ("not_looked_into", missed.told(cx)),
        ];
        Part::Form("WithFields", told)
    }
}

impl Call<'_, '_, '_> {
    /// What another tactic has written is handed on as it is, also as a part. None: the proof holds no such term.
    fn as_handed(&mut self, by: By, known: &mut Map<usize, Option<Tm>>) -> Option<Tm> {
        self.tc.m.deeper();
        let By::Made(k) = by else { return None };
        if let Some(&known) = known.get(&k) {
            return known;
        }
        let state = &self.rules.search;
        let Making::Applied((head, _), args, _) = &state.makings[k] else {
            return None;
        };
        let (head, args, handed) = (*head, args.clone(), state.handed.contains(&k));
        let parts = handed && matches!(head, Head::Body(_));
        let inner = |it: &(Proof, Val)| parts.then(|| self.as_handed(it.0.by, known))?;
        let inner = Vec::from_iter(args.iter().map(inner));
        let it = (handed && (!parts || inner.iter().any(Option::is_some))).then(|| {
            let (cx, m) = (self.tc.cx, &mut *self.tc.m);
            let read = |(it, inner): (&(Proof, Val), Option<Tm>)| {
                inner.unwrap_or_else(|| m.quote_at(cx, it.0.val, it.1))
            };
            let args = Vec::from_iter(args.iter().zip(inner).map(read));
            match head {
                Head::Function(term, _) => self.tc.app(term, &args),
                Head::Body(body) => self.tc.m.instantiate(body, &args),
            }
        });
        known.insert(k, it);
        it
    }

    /// Keeps the making of a proof by another tactic, by an empty type or by parts.
    pub fn hands(&mut self, val: Val, making: Making) -> Proof {
        let next = self.rules.search.makings.len();
        self.rules.search.handed.insert(next);
        self.seeker().keep(val, making)
    }
}

/// The element of a record type with no field, where no entry of the list has to be read and no other element can be meant.
fn at_once(tc: &mut Tc, given: &Given) -> Option<Tm> {
    let a_name = |it: &crate::list::Entry| !it.back && matches!(it.is, Is::Name(_));
    let may = given.list.iter().flatten().all(a_name)
        && tc.options[0] > 0
        && tc.options[1] > 0
        && tc.m.open_blanks() == [0; 2]
        && !tc.read_by_others();
    let head = may.then(|| tc.m.force(tc.goal))?;
    let (.., labels) = tc.m.record_fields(head).filter(|it| it.1.is_empty())?;
    Some(tc.mk(Node::Rec(labels, &[])))
}

/// A first attempt, and before a refusal the later ones.
pub fn search(tc: &mut Tc, given: Given) -> Res<Made> {
    let list = given.list_text.map(|it| ("list", quoted(it)));
    let (doing, steps) = (list.into_iter().collect(), tc.options[3]);
    tc.doing = Part::Form("search-proves", doing);
    // (more than the default is given by a second course of the call, through `Tc::more`)
    let steps = steps.min(OPTIONS[3]);
    let bound = |k: usize| match tc.options[k] {
        it if k > 0 && it == OPTIONS[k] => tc.more(it) as u32,
        it => it.min(u32::MAX.into()) as u32,
    };
    let [depth, fits, parts] = [0, 1, 2].map(bound);
    tc.under_the_ceiling(steps, |tc| {
        if let Some(it) = at_once(tc, &given) {
            if tc.stands.unfoldable {
                tc.note(tc.at, "stands-where-others-may-unfold", Vec::new());
            }
            return Ok(Made::of(it));
        }
        let list = List::read(tc, &given, false)?;
        determined(tc, "search-goal-is-not-determined")?;
        let (cx, goal) = (tc.cx, tc.goal);
        let mut call = Call {
            tc,
            list: &list,
            rules: list.rules(),
            depth,
            fits,
            parts,
            has_a_list: given.list.is_some(),
            asked: Default::default(),
            kept: Kept::default(),
            parts_have: (0, None),
        };
        call.rules = call.fresh_rules();
        let found = match call.attempt(goal)? {
            Ok(found) => found,
            Err(mut tried) => {
                let no = call.refusal(goal, &tried);
                call.tc.has_refused(&no);
                match call.before_refusing(goal, &mut tried)? {
                    Some(found) => found,
                    None => return Err(call.refusal_with_advice(goal, &tried)),
                }
            }
        };
        call.puts(AtHand::Facts);
        call.notes_of_rewriting(false);
        let handed = call.as_handed(found.0.by, &mut Map::default());
        let proof = handed.unwrap_or_else(|| call.tc.m.quote_at(cx, found.0.val, goal));
        call.notes(found, proof);
        Ok(Made::of(call.with_the_lets(proof)))
    })
}
