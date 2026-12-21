// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The searches of a call, in their order. A *course* is a first search with the searches that are made after its refusal.
//!
//! Means that a first search leaves out come in two ways. Where a case is left open they are switched on in place, on a share of
//! steps ([`Search::with_more_means`]). Where a count has ended the search, or a means bears on how terms are read, a new search is made.

use super::facts::Chains;
use super::keys::{Lemma, Source};
use super::proof::P;
use super::search::Goal;
use super::told::{self, Count};
use super::{
    Bounds, Call, Closed, ForASearch, GENERATIONS, STEPS, Search, Stop, Try, list, plain, probe,
};
use crate::matcher::HeldBack;
use crate::no::{No, Part};
use crate::omega::kit::{self, Kit, Piece};
use crate::{Given, Made, Res, Tc};
use antt_tree::call::Follows;
use antt_values::{Cx, Tm, Val};
use std::rc::Rc;

/// By how many steps one computation may overrun a search: of `grind`, of `grind_qf`, and of `search`'s question.
const MARGIN: [u64; 3] = [1_740_000, 500_000, 740_000];
/// A larger `steps n` counts as this.
const MOST: u64 = 12_800_000;
/// How deep the computations of a try may nest.
const DEEP: u32 = 30_000;
/// The most steps of a search that reads records or counts chains in another way: after a count has ended the first, and after the
/// first has come to an open case past a count.
const AFTER_A_COUNT: [u64; 2] = [300_000, 60_000];
/// The steps in which to see whether reading code by its parts may serve.
const A_LOOK: u64 = 100_000;
/// A further search is made only if so many steps are left.
const KEPT: u64 = 500_000;

/// The steps, counts and means of one search.
#[derive(Clone, Copy)]
pub struct How {
    pub steps: u64,
    /// the thousandths of the usual counts that it has
    pub share: u64,
    /// how long a chain of instances may grow
    pub chain: u8,
    pub means: Means,
    /// values are checked where a case stays open
    pub checks: bool,
    /// its refusal may be told
    pub tells: bool,
    /// more means may be switched on in an open case
    pub goes_on: bool,
    /// a probe tries the call of `grind_qf` that it offers
    pub offers: bool,
}

/// The means that are not always on.
#[derive(Clone, Copy, Default, PartialEq)]
pub struct Means {
    /// each congruence through code is checked, and no line is written as a call
    pub careful: bool,
    /// code is read over all parts that name none of its binders
    pub parts: bool,
    /// `λ x. f x` is left as it is written
    pub long_functions: bool,
    /// values are read far down
    pub far: bool,
    /// code is read deeper inside other code
    pub deep_code: bool,
    /// of a hypothesis that is not determined, the fields that are determined serve alone
    pub determined: bool,
    /// how chains of records are read
    pub chains: Chains,
    /// records that are merely lifted above `Type 0` wait, as large ones do
    pub lifted_wait: bool,
    /// cases inside cases do not lengthen a chain of instances
    pub flat_cases: bool,
    /// a try or an instance that nests deep is given up
    pub shallow: bool,
    /// all proofs of a type that ends in an empty type are one term, as they are to the kernel
    pub one_proof: bool,
    /// all closed cases teach, and not only absurd ones
    pub learns: bool,
    /// no other text reads the term
    pub unread: bool,
    /// other text reads the term, and the goal asks for a value: means that could change the value wait
    pub holds_back: bool,
    /// laws at instances that have unfolded, factors written out, the step of a power, far pairs compared
    pub more: bool,
    /// keys fit more terms, and more still
    pub wide: bool,
    pub widest: bool,
    /// powers are opened by their exponents
    pub exponents: bool,
    /// truncations are opened, and proofs joined
    pub proofs: bool,
}

/// What a search has met, by which later ones are asked for.
#[derive(Clone, Copy, Default)]
pub struct Met {
    /// the count that cut a reading short
    pub unread: Option<Count>,
    /// a record was sought by its name in vain, where keys might have fitted more terms
    pub a_name_waits: bool,
    /// a split for a key's sake did not close an equation as a whole
    pub not_whole: bool,
    /// one computation ran on, and was broken off
    pub a_break: bool,
    /// two terms that were wanted equal differed in what may be proofs
    pub proofs_apart: bool,
    /// the last way of reading chains of records that would make a difference, and whether a merely lifted record was met
    pub chains: Chains,
    pub lifted: bool,
    /// what the refusal is to say of truncations and proofs
    pub advice: Option<&'static str>,
    /// the count that cut work short while a value was chosen, so that no later one was tried
    pub choice_cut: Option<Count>,
    /// the choice that failed last was cut, and the next may be tried all the same
    pub passed_a_cut: bool,
    /// more means were tried in an open case
    pub went_on: bool,
    /// a lemma that the list itself names had no instance
    pub unused: bool,
    /// a call of the text that a key names has computed to another match
    pub a_call_fired: bool,
    /// a factor was written out only after splits
    pub written_late: bool,
    /// the means that might serve
    pub wants: Means,
}

impl Search<'_, '_, '_> {
    /// A count that `steps n` scales; `grind_qf` has none.
    pub fn most(&self, usual: u64) -> u64 {
        match self.ground {
            true => u64::MAX,
            false => self.tc.more(usual * self.how.share / 1_000),
        }
    }

    /// A number that changes when more means are switched on, so that what was tried once in a case is tried again.
    pub fn epoch(&self) -> u64 {
        let it = &self.how.means;
        let on = [it.more, it.wide, it.widest, it.exponents, it.proofs];
        on.into_iter().filter(|&it| it).count() as u64
    }

    /// What `work` gives, unless it nests too deep; the caller then puts the case back. If the term could depend on what is given up,
    /// the whole search ends.
    pub fn unless_deep<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (shallow, meter) = (self.how.means.shallow, &mut self.tc.m.meter);
        let fits = |n: u32, bit: u32| match meter.may_nest(n | 1 << bit) {
            true => n | 1 << bit,
            false => n,
        };
        let room = (0..20).rev().fold(0, fits);
        let outer = (meter.mark().1 + 3 * room).div_ceil(3);
        meter.nests_at_most(if shallow {
            outer - room + room.min(DEEP)
        } else {
            outer
        });
        let reach = self.tc.reach.len();
        let work = || crate::tc::not_too_deep(self, |it| it.tc, work);
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
        self.tc.m.meter.nests_at_most(outer);
        self.tc.reach.truncate(reach);
        let done = done.unwrap_or_else(|it| std::panic::resume_unwind(it));
        if done.is_none() {
            self.broken.at(Count::Nesting);
        }
        if done.is_none() && !shallow {
            (self.met.wants.shallow, self.how.means.shallow) = (true, self.call.is_plain(self.tc));
            if !self.how.means.shallow {
                antt_values::limit::limit(antt_values::Limit::Nesting)
            }
        }
        done
    }

    /// The text around is to be read once more, and may then give another term, so the late means wait for that.
    pub fn is_read_again(&mut self) -> bool {
        self.tc.follows().any(Follows::A_READING) && !self.call.is_plain(self.tc)
    }

    /// Tries the means that the search has left out so far, in a case that has no others left. One that serves stays on.
    pub fn with_more_means(&mut self, goal: Goal, first: Stop) -> Try<P> {
        let fails = first.is_final();
        if fails || self.tries > 0 || !self.how.goes_on || self.met.a_break || self.is_read_again()
        {
            return Err(first);
        }
        self.met.wants.wide |= self.may_fit_wider();
        self.met.wants.proofs |= !self.call.for_search && self.a_level_is_said();
        self.met.went_on = true;
        let part = self.how.steps / 16;
        let stages: [(fn(&mut Means) -> &mut bool, u64); 5] = [
            (|it| &mut it.more, part),
            (|it| &mut it.wide, 15_000),
            (|it| &mut it.widest, 15_000),
            (|it| &mut it.exponents, part),
            (|it| &mut it.proofs, 50_000 * self.how.share / 1_000),
        ];
        let (before, until) = (self.how.means, self.until);
        // (`search`'s question has the first alone)
        let due = if self.call.for_search {
            1
        } else {
            stages.len()
        };
        for (which, steps) in stages.into_iter().take(due) {
            if !*which(&mut self.met.wants) || std::mem::replace(which(&mut self.how.means), true) {
                continue;
            }
            self.how.means.more |= !self.ground;
            let held = std::mem::take(&mut self.how.means.holds_back);
            let truncated = self.has_a_shut_truncation() || self.truncates(goal.is).is_some();
            let idle = self.how.means.proofs && !(truncated || self.a_level_is_said());
            let steps = match (held, idle) {
                (true, _) => self.how.steps,
                (_, true) => steps.min(15_000),
                _ => steps,
            };
            self.until = until.max(self.steps() + self.tc.for_a_step(steps));
            // (the last keys and unrolling may serve once proofs are joined)
            if held || self.how.means.proofs {
                self.spent_late[if held { 0 } else { 2 }..].fill(0);
            }
            let done = self.a_stage(steps, |it| it.close(goal));
            if let Ok(p) = done {
                self.until = self.steps() + self.tc.for_a_step(self.how.steps);
                self.first_no = self.first_no.take().or(Some(self.refusal(first)));
                return Ok(p);
            } else if done.as_ref().is_err_and(Stop::is_final) {
                return done;
            }
            self.until = until;
        }
        self.how.means = before;
        self.met.advice = match self.has_a_shut_truncation() {
            true => Some("grind-a-truncation-is-shut"),
            false => (self.proofs_stay_apart()).then_some("grind-proofs-keep-two-apart"),
        };
        Err(first)
    }
}

/// How a search has ended with no term to give.
struct Ended {
    no: Box<No>,
    met: Met,
    fault: Option<Fault>,
}

/// What is wrong with the proof that it found.
#[derive(PartialEq)]
enum Fault {
    IllTyped,
    /// it names something that is not determined
    Open,
}

/// Makes one search, and checks the term that it finds.
fn one_search(tc: &mut Tc, call: &Call, how: &How, margin: u64) -> Result<Tm, Ended> {
    let most = tc.for_a_step(how.steps + margin);
    let spells = tc.m.reads_empty_types;
    tc.m.reads_empty_types &= !how.means.one_proof;
    let mut s = Search::new(
        tc,
        call,
        How {
            steps: how.steps.min(most),
            ..*how
        },
    );
    let run = |s: &mut Search| crate::tc::within(s, |it| it.tc, most, Search::run);
    let reach = s.tc.reach.len();
    let done = crate::tc::not_too_deep(&mut s, |it| it.tc, run);
    s.tc.reach.truncate(reach);
    s.tc.m.reads_empty_types = spells;
    s.met.a_break |= !matches!(done, Some(Some(_)));
    let done = done.unwrap_or(Some(Err(Stop::Count(Count::Nesting))));
    let (proof, term) = match done.unwrap_or(Err(Stop::Count(Count::Steps))) {
        Ok(it) => it,
        Err(stop) => {
            let no = s.refusal(stop);
            let no = s.first_no.take().filter(|_| !no.goal_fails).unwrap_or(no);
            let listed = |it: &&Rc<Lemma>| matches!(it.of, Source::List(k) if !call.list[k as usize].by_a_set);
            let unused = |it: &Rc<Lemma>| !s.was_taken(it.number);
            s.met.unused = s.all_lemmas().iter().filter(listed).any(unused);
            if !(no.goal_fails || s.met.a_break) {
                s.how.means.shallow = true;
                s.met.wants.parts = s
                    .a_try(A_LOOK, |it| Ok(it.codes_may_meet()))
                    .unwrap_or(false);
            }
            let (met, fault) = (s.met, None);
            return Err(Ended { no, met, fault });
        }
    };
    let term = s.tc.m.zonk(call.cx, term);
    if let Some(open) = s.tc.m.first_in_term(term) {
        let what = match call.ground {
            true => "the proof that `grind_qf` has found",
            false => "the proof that `grind` has found",
        };
        let no = match s.is_heard() {
            true => No::not_determined(s.tc.at, Part::Tm(call.cx, term), what).about(open),
            // (`first_of` goes on to its next call)
            false => told::ill_typed(s.tc, call, term),
        };
        let (met, fault) = (s.met, Some(Fault::Open));
        return Err(Ended { no, met, fault });
    }
    let checked = match (call.cx, call.goal) == (s.tc.cx, s.tc.goal) {
        true => s.tc.check_the_proof(term),
        false => s.tc.check_what_is_made(call.cx, term, call.goal),
    };
    if checked.is_err() {
        let no = told::ill_typed(s.tc, call, term);
        let (met, fault) = (s.met, Some(Fault::IllTyped));
        return Err(Ended { no, met, fault });
    }
    if call.chose_past_a_cut.get() && (call.cx, call.goal) == (s.tc.cx, s.tc.goal) {
        let chosen = ("chosen", Part::Tm(call.cx, term));
        s.tc.note(s.tc.at, "chose-data", vec![chosen]);
    }
    probe::offer(s, proof);
    Ok(term)
}

/// When a new search is made: after a count; after any refusal if any term serves; the same as a last try; if nothing follows
/// the refusal.
#[derive(Clone, Copy)]
enum When {
    Cut,
    Refused,
    Last,
    Alone,
}

/// All searches of one course.
fn a_course(tc: &mut Tc, call: &Call, asked: How) -> Result<Tm, Ended> {
    tc.m.meter.probe();
    let (grind, text, began) = (!call.ground, !call.for_search, tc.steps());
    let margin = MARGIN[if text { call.ground.into() } else { 2 }];
    let (first, mut how) = (one_search(tc, call, &asked, margin), asked);
    let first = match first {
        Err(it) if !it.no.goal_fails => it,
        done => return done,
    };
    if text && how.tells {
        tc.has_refused(&first.no);
    }
    let (took, whole, base) = (tc.steps() - began, how.steps, how.means);
    (how.checks, how.tells) = (false, false);
    let [ill_typed, open] = [Fault::IllTyped, Fault::Open].map(|it| first.fault == Some(it));
    if text && (ill_typed && !base.careful || open && !base.determined) {
        let careful = base.careful || ill_typed;
        let determined = open || tc.m.open_blanks() != [0; 2];
        let means = Means {
            careful,
            determined,
            ..asked.means
        };
        return a_course(tc, call, How { means, ..how }).map_err(|_| first);
    }
    let cut = told::count_of(&first.no).is_some() || tc.more(whole) > whole;
    let open = (first.no.fields.iter()).any(|it| it.0 == "so_far" && !matches!(it.1, Part::Absent));
    let small = AFTER_A_COUNT[usize::from(open)].min(tc.room() / 25);
    let mut met = first.met;
    // To read more does not serve a search that has read too much, nor to read anew a `grind_qf` that has spent its steps.
    let full = told::count_of(&first.no) == Some("Terms");
    let spent = !grind && told::count_of(&first.no) == Some("Steps");
    let empty = tc.m.has_met_an_empty_type();
    let wider = if met.a_name_waits {
        whole / 16
    } else {
        whole / 40
    };
    // (wider keys make more instances, so that search is longer)
    let switched_on = whole / if met.wants.wide { 6 } else { 16 };
    let deeper = (2 * took).max(60_000).min(whole / 2).min(tc.room() / 8);
    let anew: [(When, u64, &dyn Fn(&Met, &mut Means) -> bool); 13] = [
        (When::Cut, small, &|met, it| {
            it.chains = Chains::Whole;
            grind && it.chains <= met.chains && !met.a_break
        }),
        (When::Cut, small, &|met, it| {
            it.chains = Chains::Near;
            grind && it.chains <= met.chains && !met.a_break
        }),
        (When::Cut, small, &|met, it| {
            it.lifted_wait = true;
            grind && text && met.lifted && !met.a_break
        }),
        (When::Cut, small, &|met, it| {
            it.flat_cases = true;
            text && met.wants.flat_cases && !met.a_break
        }),
        // These could not be switched on in place, since no case was left open. Wider keys get this search either way.
        (
            When::Cut,
            switched_on,
            &|&Met { wants, went_on, .. }, it| {
                (it.more, it.wide, it.exponents) = (wants.more, wants.wide, wants.exponents);
                it.proofs = wants.proofs;
                let any = *it != base;
                it.holds_back = false;
                text && any && (!went_on || wants.wide)
            },
        ),
        (When::Refused, whole / 16, &|met, it| {
            (it.more, it.exponents) = (true, met.wants.exponents);
            met.written_late
        }),
        (When::Refused, wider, &|met, it| {
            (it.more, it.wide, it.widest) = (true, true, met.wants.widest);
            let unused = met.unused && (met.wants.wide || met.wants.widest);
            let unused = grind && (unused || met.a_call_fired);
            (met.a_name_waits || unused && !met.a_break) && !base.wide
        }),
        (When::Refused, deeper, &|met, it| {
            it.deep_code = true;
            grind && met.wants.deep_code
        }),
        (When::Last, whole / 8, &|met, it| {
            it.one_proof = true;
            (empty || met.wants.one_proof) && !met.a_break
        }),
        (When::Last, whole / 8, &|met, it| {
            it.long_functions = true;
            met.wants.long_functions
        }),
        (When::Last, whole / 8, &|met, it| {
            (it.parts, it.shallow) = (true, met.wants.shallow);
            met.wants.parts
        }),
        (When::Alone, whole / 8, &|met, it| {
            it.shallow = true;
            met.wants.shallow && met.a_break
        }),
        (When::Last, whole / 32, &|met, it| {
            (it.far, it.parts) = (true, true);
            met.wants.far
        }),
    ];
    for (when, steps, wanted) in anew {
        let mut means = base;
        let wanted = wanted(&met, &mut means) && tc.room() > KEPT;
        let wanted = wanted && !(full && (means.far || means.deep_code));
        let wanted = wanted && !(spent && (means.deep_code || means.one_proof));
        let last = |tc: &mut Tc| tc.has_the_last_word() && !(means.parts && tc.may_wait());
        let due = wanted
            && match when {
                When::Cut => cut && met.choice_cut.is_none(),
                When::Refused => text && call.takes_any_term(tc),
                When::Last => text && call.takes_any_term(tc) && tc.unless_brief(last),
                When::Alone => text && tc.unless_brief(|tc| call.has_the_end(tc)),
            };
        if due {
            let (steps, offers) = (steps.min(tc.room().saturating_sub(KEPT)), !means.parts);
            let goes_on = how.goes_on && !(met.went_on && matches!(when, When::Cut));
            match one_search(
                tc,
                call,
                &How {
                    steps,
                    means,
                    offers,
                    goes_on,
                    ..how
                },
                margin.min(steps),
            ) {
                Err(it) => met.wants = met.wants.with_the_readings(it.met.wants),
                done => return done,
            }
        }
    }
    Err(first)
}

impl Means {
    /// Adds what `of` wants of the means that bear on how terms are read.
    fn with_the_readings(mut self, of: Means) -> Means {
        self.deep_code |= of.deep_code;
        self.long_functions |= of.long_functions;
        self.parts |= of.parts;
        self.far |= of.far;
        self.shallow |= of.shallow;
        self
    }
}

impl How {
    /// A first search.
    fn new(steps: u64, share: u64, means: Means) -> How {
        let [checks, tells, goes_on, offers] = [true; 4];
        How {
            steps,
            share,
            chain: GENERATIONS,
            means,
            checks,
            tells,
            goes_on,
            offers,
        }
    }
}

impl Call {
    fn first_means(&self, tc: &mut Tc) -> Means {
        let (read, any) = (
            tc.read_by_others() || tc.stands.unfoldable,
            self.takes_any_term(tc),
        );
        let (holds_back, learns) = ((read || tc.stands.named) && !any, !read && any);
        Means {
            holds_back,
            learns,
            unread: !read,
            ..Means::default()
        }
    }

    pub fn is_plain(&self, tc: &mut Tc) -> bool {
        let is =
            |tc: &mut Tc| plain::is_plainly_a_proposition(tc, (self.cx, self.goal), &self.pieces);
        *(self.plain).get_or_init(|| tc.a_look(50_000, is) == Some(true))
    }

    /// No one who reads the term can tell it from another.
    pub fn is_as_any_other(&self, tc: &mut Tc) -> bool {
        let read = tc.read_by_others() || tc.stands.unfoldable || tc.stands.in_a_type;
        !read || self.is_plain(tc)
    }

    /// The same, and nothing follows a refusal.
    fn has_the_end(&self, tc: &mut Tc) -> bool {
        tc.a_no_stands() && self.is_as_any_other(tc)
    }

    /// The goal asks for no value, so that any proof serves.
    pub fn takes_any_term(&self, tc: &mut Tc) -> bool {
        let asks = |tc: &mut Tc| plain::asks_for_no_value(tc, (self.cx, self.goal), &self.pieces);
        *(self.any_term).get_or_init(|| tc.a_look(50_000, asks) == Some(true))
    }
}

/// For a probe: runs the call of `grind_qf`. If it fails, the count that it met, if any.
pub fn on_trial(tc: &mut Tc, call: &Call) -> Result<(), Option<&'static str>> {
    let learns = call.takes_any_term(tc);
    let how = How::new(
        call.steps,
        1_000,
        Means {
            learns,
            ..Means::default()
        },
    );
    let done = a_course(
        tc,
        call,
        How {
            checks: false,
            ..how
        },
    );
    done.map(|_| ()).map_err(|it| told::count_of(&it.no))
}

/// See [`super::grind`].
pub fn of_the_text(tc: &mut Tc, given: Given, ground: bool) -> Res<Made> {
    tc.doing = Part::Word(if ground {
        "grind-qf-deciding"
    } else {
        "grind-deciding"
    });
    let (cx, goal) = (tc.cx, tc.goal);
    if let Some(open) = tc.first_open(cx, goal) {
        let goal = tc.without_lets(cx, goal);
        return Err(told::not_determined(
            tc,
            (goal, "the goal", tc.at),
            open,
            ground,
        ));
    }
    let (pieces, others) = kit::apart(tc, given.list.into_iter().flatten().chain(given.own));
    let kit = Kit::of(tc, &pieces).ok_or_else(|| told::no_kit(tc, ground))?;
    let list = list::read(tc, others, ground)?;
    tc.needs_the_hypotheses();
    let steps = tc.options[0].min(MOST);
    let any_term = Default::default();
    let mut call = Call {
        kit,
        pieces,
        cx,
        goal,
        ground,
        for_search: false,
        steps,
        list,
        any_term,
        plain: Default::default(),
        chose_past_a_cut: Default::default(),
    };
    let read = tc.read_by_others() || tc.stands.unfoldable;
    let means = call.first_means(tc);
    let how = How::new(steps, (steps * 1_000 / STEPS).clamp(100, 1_000), means);
    let term = a_course(tc, &call, how).or_else(|mut first| {
        let due = |tc: &mut Tc| call.has_the_end(tc);
        if !ground && told::lacks_a_value(&first.no) && tc.room() >= KEPT && tc.unless_brief(due) {
            call.list.retain(|it| !it.is_a_lemma || it.filled.is_some());
            call.ground = true;
            let means = Means::default();
            match a_course(
                tc,
                &call,
                How {
                    steps: steps / 4,
                    checks: false,
                    means,
                    ..how
                },
            ) {
                Ok(term) => {
                    tc.note(tc.at, "grind-as-grind-qf", Vec::new());
                    return Ok(term);
                }
                Err(it) if told::count_of(&it.no).is_none() => {
                    told::was_tried_on_facts_alone(&mut first.no)
                }
                Err(_) => {}
            }
        }
        Err(first.no)
    })?;
    if read {
        let code = match tc.read_by_others() {
            true => "stands-where-others-read",
            false => "stands-where-others-may-unfold",
        };
        tc.note(tc.at, code, Vec::new());
    }
    Ok(Made::of(term))
}

/// See [`super::closes`].
pub fn for_a_search(
    tc: &mut Tc,
    (cx, goal): (Cx, Val),
    (pieces, listed): (&[Piece], &[ForASearch]),
    [more, last]: [&HeldBack; 2],
    (steps, chain, share): Bounds,
) -> Res<Closed> {
    let Some(kit) = Kit::of(tc, pieces) else {
        return Ok(Closed::NotRead);
    };
    let doing = std::mem::replace(&mut tc.doing, Part::Word("grind-deciding-for-a-search"));
    let (pieces, list, any_term) = (pieces.to_vec(), Vec::new(), Default::default());
    let mut call = Call {
        kit,
        pieces,
        cx,
        goal,
        ground: false,
        for_search: true,
        steps,
        list,
        any_term,
        plain: Default::default(),
        chose_past_a_cut: Default::default(),
    };
    let how = How::new(
        if last.on { steps / 8 } else { steps },
        share,
        Means::default(),
    );
    let states = |tc: &mut Tc| {
        let mut s = Search::new(tc, &call, how);
        let it = s.stated(goal);
        s.is_a_statement(it).unwrap_or(true)
    };
    let read = tc.a_look(MARGIN[2], states) != Some(false) && (!last.on || call.takes_any_term(tc));
    let done = read.then(|| {
        call.list = list::of_a_search(tc, cx, listed);
        let means = Means {
            more: more.on,
            parts: last.on,
            ..call.first_means(tc)
        };
        let (goes_on, offers) = (call.takes_any_term(tc), !last.on);
        a_course(
            tc,
            &call,
            How {
                chain,
                means,
                goes_on,
                offers,
                ..how
            },
        )
    });
    tc.doing = doing;
    Ok(match done {
        None => Closed::NotRead,
        Some(Ok(term)) => Closed::Proof(term),
        Some(Err(it)) if it.met.a_break && told::count_of(&it.no) == Some("Steps") => Closed::RanOn,
        Some(Err(it)) => {
            let more_is_due = it.met.wants.more && !it.met.went_on;
            for (wanted, by) in [(more_is_due, more), (it.met.wants.parts, last)] {
                by.wanted.update(|was| was || wanted && !it.no.goal_fails);
            }
            Closed::Refused(it.no)
        }
    })
}
