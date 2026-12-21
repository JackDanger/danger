// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusals and their advice, in the forms that antt-elab declares.

use super::check::{Checked, Unchecked};
use super::list::Listed;
use super::says::{Says, St};
use super::search::Goal;
use super::shown::FEW;
use super::terms::Head;
use super::trail::{Now, undone};
use super::{Call, Search, Stop, Try};
use crate::list::Entry;
use crate::no::{Class, Fields, No, Part};
use crate::tc::Tc;
use antt_tree::Place;
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{BlankId, Tm, Val, View};
use std::cell::Cell;

const COUNT_MET: &str = "grind-count-met";
const OUTSIDE: &str = "grind-outside-the-fragment";
/// The steps for what a refusal shows.
const FOR_WORDS: u64 = 100_000;
/// Whether a cut bars later choices also at a record with values in a body that no other text reads.
const EVERYWHERE: bool = false;
/// The steps of one look for advice.
const A_LOOK: u64 = 2_000;

/// Mirrors an enum of antt-elab's, whose variants are handed over by name.
macro_rules! named {
    ($name:ident: $($form:ident $({ $field:ident: $ty:ty })?),*) => {
        #[derive(Clone, Copy, PartialEq, Debug)]
        pub enum $name { $($form $({ $field: $ty })?),* }
        impl $name {
            fn name(self) -> &'static str {
                match self { $($name::$form { .. } => stringify!($form)),* }
            }
        }
    };
}

named!(Count: Steps, Splits { too_deep: bool }, Cases, Terms, Instances, Ways, Reach, Matches, Comparisons, Arithmetic, Depth,
    Types, Pairs, Unrolled, Arguments, Records, Size, Check, Nesting);
named!(Outside: GoalOverTheInterval, ValueToBeFound, DataType, TypeNotTold);

undone! {
    pub struct Cuts {
        /// the count that has left something undone on the way to the case
        by: Now<Option<Count>>,
    }
}

/// The refusal for the case that was left open.
pub struct Left(pub Box<No>);

fn tactic(ground: bool) -> Part {
    Part::Word(if ground { "grind_qf" } else { "grind" })
}

pub fn no_kit(tc: &Tc, ground: bool) -> Box<No> {
    let (kind, class) = (Kind::TacticRefused, Class::CallIllFormed);
    No::new(kind, class, "grind-has-no-kit", tc.at).with("tactic", tactic(ground))
}

/// For the goal or an entry: the term, what the refusal calls it, and its place.
pub fn not_determined(
    tc: &Tc,
    (term, what, at): (Tm, &'static str, Place),
    open: Result<BlankId, u32>,
    ground: bool,
) -> Box<No> {
    let code = "grind-goal-is-not-determined";
    No::new(Kind::CannotInfer, Class::NotDeterminedYet, code, at)
        .with("tactic", tactic(ground))
        .with("refusal", Part::Open(Part::Tm(tc.cx, term).into(), what))
        .about(open)
}

pub fn mark_on_an_entry(it: &Entry, ground: bool) -> Box<No> {
    let code = "grind-mark-on-an-entry";
    No::new(Kind::TacticRefused, Class::EntryUnusable, code, it.at)
        .with("tactic", tactic(ground))
        .with("entry", Part::Text(it.whole))
}

pub fn lemma_in_the_list(entry: TmId, at: Place) -> Box<No> {
    let code = "grind-qf-lemma-in-the-list";
    No::new(Kind::TacticRefused, Class::EntryUnusable, code, at).with("entry", Part::Text(entry))
}

pub fn not_admitted(at: Place) -> Box<No> {
    No::new(Kind::DependsOnUnadmitted, Class::EntryUnusable, "", at)
}

pub fn ill_typed(tc: &Tc, call: &Call, proof: Tm) -> Box<No> {
    if call.for_search {
        // (the types in `search`'s context may have no terms, so nothing is shown in it)
        return No::in_words(tc.at, "the proof that `grind` has found is not well typed");
    }
    let kind = Kind::RewriteMotiveIllTyped;
    let class = Class::KernelRefusedWhatWasBuilt;
    No::new(kind, class, "grind-proof-is-ill-typed", tc.at)
        .with("tactic", tactic(call.ground))
        .with("refusal", Part::Kernel(call.cx, proof, call.goal))
}

/// Whether this refusal says that the count `Nesting` was met. task.rs asks, to add the field `recurs`.
pub fn nested_too_deep(no: &No) -> bool {
    no.code == COUNT_MET && count_of(no) == Some("Nesting")
}

/// How often work has been broken off at a count or a share, and at which count last.
#[derive(Default)]
pub struct Broken(Cell<u64>, Cell<Option<Count>>);

impl Broken {
    pub fn at(&self, count: Count) {
        self.0.update(|it| it + 1);
        self.1.set(Some(count));
    }
}

/// For a look that gives nothing if it was broken off.
pub trait OrBroken {
    fn or_broken(self, to: &Broken) -> Self;
}

impl<T> OrBroken for Option<T> {
    fn or_broken(self, to: &Broken) -> Self {
        if self.is_none() {
            to.at(Count::Comparisons);
        }
        self
    }
}

impl Search<'_, '_, '_> {
    /// To be taken before one of several choices of a value is tried.
    pub fn breaks(&self) -> u64 {
        self.broken.0.get()
    }

    /// Whether the next choice may be tried, after one has failed. If work was broken off, the failure is no "no", and to go on
    /// would let the value turn on a count.
    pub fn may_choose_on(&mut self, since: u64) -> bool {
        let before = self.is_in_a_pause().then_some(Count::Steps);
        let cut = self
            .broken
            .1
            .get()
            .filter(|_| self.breaks() > since)
            .or(before);
        if cut.is_none() || !self.chooses() {
            return true;
        } else if !self.a_cut_bars() {
            self.met.passed_a_cut = true;
            return true;
        }
        self.met.choice_cut = cut;
        false
    }

    /// The same after a choice that had to meet these statements. If one is false at the values, by numbers or constructors, that
    /// is a plain no, and so if one is refuted. Else a value that they name, and that was left unread, counts as a cut.
    pub fn may_pass_over(&mut self, about: &[St], since: u64) -> bool {
        if !self.chooses() || about.iter().any(|&it| self.is_false_here(it)) {
            return true;
        }
        let named = Vec::from_iter(about.iter().flat_map(|&it| self.sides_named(it)));
        let forms = Vec::from_iter(named.iter().filter_map(|&n| self.form(n)));
        let all = self.all_within(&[named, forms].concat());
        if (all.iter()).any(|&n| {
            matches!(self.head(n), Head::Unread(_)) && self.form(n).is_none_or(|it| it == n)
        }) {
            self.broken.at(Count::Pairs);
        }
        let told = self.met.choice_cut;
        if self.may_choose_on(since) {
            return true;
        }
        let refuted = about.iter().any(|&it| self.is_soon_refuted(it));
        if refuted {
            self.met.choice_cut = told;
        }
        refuted
    }

    fn is_soon_refuted(&mut self, it: St) -> bool {
        let refute = |s: &mut Self| {
            s.witnesses.free.0 = true;
            let no = s.denial(it);
            s.prove(no)
        };
        let had = std::mem::take(&mut self.broken);
        let refuted = !self.tc.names_a_rigid(self.ty(it)) && self.a_try(A_LOOK, refute).is_ok();
        self.broken = had;
        refuted
    }

    /// The value is the call's own, and no count may decide it.
    pub fn a_cut_bars(&mut self) -> bool {
        !self.may_wait() && self.chooses()
    }

    /// Where other text reads the term, or the goal is closed or ends in data: whether two terms of the goal may differ, and whether it asks for a
    /// value. Last, whether they may differ, wherever the call stands.
    pub fn where_nothing_waits(&mut self) -> [bool; 3] {
        let at = &self.tc.stands;
        let others = self.tc.read_by_others() || at.unfoldable || at.named || at.in_a_type;
        let closed = self.call.cx.depth == 0 && self.tc.term_pi(self.call.goal).is_none();
        let strict = EVERYWHERE || others || closed || self.ends_in_data();
        let differ = !self.call.is_plain(self.tc);
        let read = strict && differ;
        [read, read && !self.call.takes_any_term(self.tc), differ]
    }

    fn ends_in_data(&mut self) -> bool {
        let mut end = self.call.goal;
        for _ in 0..64 {
            let Some((dom, pi)) = self.tc.term_pi(end) else {
                break;
            };
            end = self.end_at_a_variable(pi, dom);
        }
        // (an order or an equation is not read here, since terms go by the order in which they are met)
        let head = self.force(end);
        let data = match self.view(head) {
            View::Data(d, ..) => d != self.kit.le.0 && self.tc.m.data(d).info().plain,
            View::Type(_) => return true,
            _ => false,
        };
        data && {
            let end = self.stated(end);
            self.says(end) == Says::Data
        }
    }

    fn is_false_here(&mut self, it: St) -> bool {
        let (mut todo, mut left) = (vec![it], 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            let is_false = match self.says(it) {
                Says::Le(a, b) | Says::Eq(a, b) if self.node(a).holes || self.node(b).holes => {
                    false
                }
                Says::Le(a, b) => self.value(a) > self.value(b),
                Says::Eq(a, b) if self.is_a_number(a) => self.value(a) != self.value(b),
                Says::Eq(a, b) => match [a, b].map(|n| self.form(n).map(|it| self.head(it))) {
                    [Some(Head::Con(c)), Some(Head::Con(d))] => c != d,
                    _ => self.is_denied(a, b),
                },
                Says::Each => {
                    todo.extend(self.parts(it).iter());
                    false
                }
                says => says == Says::Empty,
            };
            if is_false {
                return true;
            }
        }
        false
    }

    /// The same where the choice does not come again.
    pub fn chooses_on(&mut self, since: u64) -> Try {
        match (self.may_choose_on(since), self.met.choice_cut) {
            (false, Some(count)) => Err(Stop::Count(count)),
            _ => Ok(()),
        }
    }

    /// A count has left something undone, and the search goes on. If the case stays open, the refusal names it.
    pub fn cut(&mut self, by: Count) {
        use Count::*;
        self.broken.at(by);
        if matches!(by, Depth | Types | Arguments) {
            // What is read lasts for the search, so such a cut holds in all cases.
            self.met.unread = self.met.unread.or(Some(by));
            return;
        }
        let weight = |it| match it {
            None => 0,
            Some(Comparisons) => 1,
            Some(Ways | Reach) => 2,
            Some(Instances) => 3,
            Some(_) => 4,
        };
        if weight(Some(by)) >= weight(*self.cuts.by.get()) && *self.cuts.by.get() != Some(by) {
            self.cuts.by.set(Some(by));
        }
    }

    /// Work that only serves the wording of a refusal. It is given up if it is long, and costs the search nothing.
    fn for_words<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (began, marks, mark) = (self.steps(), self.tc.marks(), self.mark());
        let steps = self.tc.for_a_step(FOR_WORDS);
        let work = |it: &mut Self| crate::tc::within(it, |it| it.tc, steps, work);
        let done = crate::tc::not_too_deep(self, |it| it.tc, work).flatten();
        self.tc.put_back(marks);
        if done.is_none() {
            self.back(&mark);
        }
        let took = self.steps() - began;
        self.tc.gives_back(took);
        done
    }

    /// The author will see the refusal: the text has made the call, and nothing around passes over its failure.
    pub fn is_heard(&self) -> bool {
        !(self.call.for_search || self.tc.stands.tried || self.tc.stands.in_a_try)
    }

    /// Values are checked outside tries, and in the try in which truncations are first opened.
    fn may_check(&self) -> bool {
        self.tries == 0 || self.how.means.proofs && (self.tries, self.stages) == (1, 1)
    }

    /// How the search ends at a case that has no means left.
    pub fn left_open(&mut self, goal: Goal) -> Stop {
        use Count::*;
        if !self.may_check() || !(self.how.tells || self.how.checks) {
            return Stop::Open(None);
        }
        let mut cut = (self.met.unread.filter(|&it| it != Depth)).or(*self.cuts.by.get());
        let has_values =
            !self.ground && matches!(cut, Some(Instances | Ways | Reach | Comparisons));
        if let Some(count) = cut.filter(|_| !has_values) {
            return Stop::Open(Some(Left(self.count_met(count, Part::Absent)).into()));
        }
        if self.lacks_a_value(goal) {
            return Stop::Outside(Outside::ValueToBeFound);
        }
        let checked = match self.how.checks && !self.tc.by_its_list_alone {
            true => self.check_values(goal),
            false => Err(Unchecked::NotFound),
        };
        if let Err(Unchecked::RanOn) = checked {
            (self.how.checks, cut) = (false, Some(Check));
            return Stop::Open(cut.map(|it| Left(self.count_met(it, Part::Absent)).into()));
        }
        if checked.is_err() && (!self.how.tells || self.tries > 0) {
            return Stop::Open(None);
        }
        let checked = checked.ok();
        self.found(goal, checked.as_ref(), cut)
    }

    /// The refusal, if a short check shows that the goal fails: a false goal is spared the late means.
    pub fn fails_by_now(&mut self, goal: Goal) -> Option<Stop> {
        let checks = self.may_check() && self.how.checks && !self.tc.by_its_list_alone;
        (checks && !self.lacks_a_value(goal)).then_some(())?;
        let checked = self.check_early(goal)?;
        Some(self.found(goal, Some(&checked), None))
    }

    fn found(&mut self, goal: Goal, checked: Option<&Checked>, cut: Option<Count>) -> Stop {
        let told = self.for_words(|it| it.finding(goal, checked, cut, true));
        let told = told.unwrap_or_else(|| self.finding(goal, checked, cut, false));
        Stop::Open(Some(Left(told).into()))
    }

    /// `in_full`: with the terms and their values.
    fn finding(
        &mut self,
        goal: Goal,
        checked: Option<&Checked>,
        cut: Option<Count>,
        in_full: bool,
    ) -> Box<No> {
        let ground = self.ground;
        let (values, more) = match in_full {
            true => self.values_shown(goal, checked),
            false => Default::default(),
        };
        let head = self.former(goal.part);
        let record = crate::fields::declared_record(self.tc.m, head);
        let shut = record
            .filter(|_| checked.is_none())
            .and_then(|r| crate::fields::shut(self.tc, r));
        // A form and no row, so that antt-elab picks among the values.
        let at = Part::Form(
            "FailsAt",
            vec![
                ("tactic", tactic(ground)),
                ("part", self.part_shown(goal)),
                ("values", Part::List(values)),
                ("more", Part::Number(more as i128)),
                ("shut", shut.unwrap_or(Part::Absent)),
            ],
        );
        let [fails, beyond, facts, unseen] = [
            (Kind::NoProofFound, "grind-goal-fails"),
            (Kind::TacticRefused, "grind-qf-beyond-the-fragment"),
            (Kind::NoProofFound, "grind-qf-not-from-the-facts"),
            (Kind::NoProofFound, "grind-not-looked-into"),
        ]
        .map(|(kind, code)| No::new(kind, Class::NothingFound, code, self.tc.at));
        let outside = match ground && checked.is_none() && in_full {
            true => self.beyond_the_fragment(goal),
            false => Vec::new(),
        };
        let mut it = if let Some(checked) = checked {
            let unnamed = self.variables_shown(&checked.unnamed);
            let mut it = fails.with("at", at).with("unnamed", Part::List(unnamed));
            it.goal_fails = true;
            it
        } else if let Some(count) = cut {
            self.count_met(count, at)
        } else if !outside.is_empty() {
            let parts = self.few_shown(&outside);
            let more = Part::Number((outside.len() - parts.len()) as i128);
            (beyond.with("parts", Part::List(parts)).with("more", more)).with("at", at)
        } else {
            let equations = match in_full {
                true => self.equations_left(goal),
                false => Vec::new(),
            };
            let (terms, sealed) =
                self.not_looked_into(goal, if in_full { FEW - equations.len() } else { 0 });
            let it = match ground {
                true => facts,
                false => self.with_what_was_idle(unseen),
            };
            let it = it
                .with("terms", Part::List(terms))
                .with("equations", Part::List(equations))
                .with("at", at);
            match self.is_heard() && !sealed.is_empty() {
                true => it.with(
                    "@unfold",
                    Part::List(sealed.iter().map(|d| Part::Ref(d.0)).collect()),
                ),
                false => it,
            }
        };
        if in_full && !(self.call.for_search || self.tc.stands.tried) {
            let part = self.is_heard().then(|| self.part_closed(goal)).flatten();
            (it.fields).extend(part.map(|it| ("@parts", Part::List(vec![it]))));
            let looks = |it: &mut Self| {
                crate::tc::within(it, |it| it.tc, A_LOOK, |it| it.a_side_is_data(goal))
            };
            if !ground && checked.is_none() && looks(self) == Some(true) {
                it = advised(it, "grind-a-side-is-data", Vec::new());
            }
        }
        it
    }

    /// The part is data with no recursive or dependent field, which as a whole is no statement though one of its fields is.
    fn a_side_is_data(&mut self, goal: Goal) -> bool {
        let ty = self.former(goal.part);
        let (Says::Data, View::Data(d, ..)) = (self.says(goal.part), self.view(ty)) else {
            return false;
        };
        let info = self.tc.m.data(d).info();
        let flat = |it: &antt_values::data::ConInfo| {
            it.recs.iter().all(Option::is_none) && !it.dependent.contains(&true)
        };
        info.plain
            && info.cons.iter().all(flat)
            && (info.cons.iter().zip(0..)).any(|(con, c)| {
                (0..con.fields.len()).any(|k| {
                    let field = self.tc.m.entry_type(ty, c, k, |_, _| Val::STAR);
                    let field = self.stated(field);
                    matches!(self.is_a_statement(field), Ok(true))
                })
            })
    }

    fn not_taken_row(&mut self) -> Part {
        let told = !(self.ground || self.tc.may_be_passed_over());
        let all = told.then(|| self.for_words(Self::not_taken)).flatten();
        Part::Row(vec![("hypotheses", Part::List(all.unwrap_or_default()))])
    }

    fn with_what_was_idle(&mut self, no: Box<No>) -> Box<No> {
        let [fit_nothing, never_applied] = self.idle_names().map(Part::List);
        no.with("a_general_fact", Part::Flag(self.has_a_general_fact()))
            .with("fit_nothing", fit_nothing)
            .with("never_applied", never_applied)
            .with("not_taken", self.not_taken_row())
    }

    fn count_met(&mut self, count: Count, so_far: Part) -> Box<No> {
        use Count::*;
        let scaled = matches!(
            count,
            Splits { too_deep: false } | Cases | Terms | Matches | Instances
        );
        let lowered = scaled && !self.ground && self.how.share < 1_000;
        let form = match count {
            Steps => Part::Form(
                "Steps",
                vec![("most", Part::Number(self.tc.more(self.call.steps).into()))],
            ),
            _ => Part::Word(count.name()),
        };
        No::new(Kind::TacticRefused, Class::BoundMet, COUNT_MET, self.tc.at)
            .with("tactic", tactic(self.ground))
            .with("count", form)
            .with("lowered", Part::Flag(lowered))
            .with("too_deep", Part::Flag(count == Splits { too_deep: true }))
            .with("so_far", so_far)
            .with("not_taken", self.not_taken_row())
    }

    /// The refusal of a search that has ended so.
    pub fn refusal(&mut self, stop: Stop) -> Box<No> {
        let ground = self.ground;
        let mut no = match stop {
            Stop::Open(Some(ref left)) if left.0.goal_fails => left.0.clone(),
            Stop::Open(Some(_)) | Stop::Outside(_) if let Some(count) = self.met.choice_cut => {
                self.count_met(count, Part::Absent)
            }
            Stop::Open(Some(left)) => left.0,
            Stop::Count(count) => self.count_met(count, Part::Absent),
            Stop::Outside(_) if self.has_steps().is_err() => {
                self.count_met(Count::Steps, Part::Absent)
            }
            Stop::Outside(met) => No::new(
                Kind::TacticRefused,
                Class::NothingFound,
                OUTSIDE,
                self.tc.at,
            )
            .with("tactic", tactic(ground))
            .with("met", Part::Word(met.name()))
            .with("facts_alone", Part::Flag(ground)),
            Stop::Open(None) => return No::in_words(self.tc.at, "no proof was found"),
        };
        if let Some(code) = self.met.advice.filter(|_| !no.goal_fails) {
            no = advised(no, code, vec![("who", tactic(ground))]);
        }
        if self.met.unread == Some(Count::Depth) && !no.goal_fails {
            no = advised(no, "grind-a-statement-is-deep", Vec::new());
        }
        if let Some(entry) = self.for_words(Self::leaves_a_level).flatten() {
            let code = match ground {
                true => "grind-qf-level-left-open",
                false => "grind-level-left-open",
            };
            no = advised(no, code, vec![("entry", Part::Text(entry))]);
        }
        if !self.call.for_search {
            let met = self.for_words(Self::sealed_names).unwrap_or_default();
            no = no.with("@met", Part::List(met));
        }
        no
    }

    /// The first entry that is a term with a level which no argument tells.
    fn leaves_a_level(&mut self) -> Option<TmId> {
        let call = self.call;
        let mut terms = (call.list.iter()).filter(|it| !(it.bare || it.function.levels.is_empty()));
        let untold = |it: &&Listed| {
            let (args, _) = self.tc.open_some(it.function.ty, &[], 64);
            let mut told = Vec::new();
            for x in crate::lemma::open_of(&args) {
                let ty = self.force(x.ty);
                told.extend(
                    (ty.as_universe().and_then(|l| self.tc.m.terms.atom(l))).map(|it| it.0),
                );
            }
            call.ground || it.function.levels.iter().any(|p| !told.contains(p))
        };
        terms.find(untold)?.text
    }
}

/// With a line of advice.
pub fn advised(no: Box<No>, code: &'static str, fields: Fields) -> Box<No> {
    no.with("@more", Part::Form(code, fields))
}

/// Notes in the refusal that the call has been made as one of `grind_qf` too.
pub fn was_tried_on_facts_alone(no: &mut No) {
    let flag = no.fields.iter_mut().filter(|it| it.0 == "facts_alone");
    flag.for_each(|it| it.1 = Part::Flag(true));
}

/// The name of the count that the refusal has met.
pub fn count_of(no: &No) -> Option<&'static str> {
    no.fields.iter().find_map(|it| match it {
        ("count", Part::Word(name) | Part::Form(name, _)) => Some(*name),
        _ => None,
    })
}

/// No value was found for a field of the goal.
pub fn lacks_a_value(no: &No) -> bool {
    (no.fields.iter()).any(|it| matches!(it, ("met", Part::Word("ValueToBeFound"))))
}
