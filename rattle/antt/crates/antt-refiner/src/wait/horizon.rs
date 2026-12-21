// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The end of a text, and work that is kept or dropped whole.

use super::*;
use crate::unify::Guess;
use antt_tree::syntax::DeclKind;
use antt_tree::syntax::Tm as Text;
use antt_values::conv;
use antt_values::{Set, View};

/// How much had been made at some point.
#[derive(Clone, Copy, Default, PartialEq)]
pub struct Mark {
    pub(super) jobs: u32,
    /// jobs that were posted since, and do not count
    but: (u32, u32),
    /// how many terms had been taken up
    pub(super) resumed: u32,
    pub blanks: u32,
    pub levels: u32,
}

/// What a horizon does with terms that still wait.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ends {
    /// nothing later can decide them
    TheText,
    /// the same at the end of a signature, a body or a clause, from which no term goes on
    TheWhole,
    /// nothing later can decide those of an entry of a tactic's list, though the text around it goes on
    AnEntry(Ending),
    /// later text may, but what is asked here cannot wait
    ForNow,
    /// what is asked here can wait: only what the text itself has posted is given more means
    ItsOwn,
    /// later text may, and nothing is asked here: a signature that another follows
    ForLater,
    /// nothing later can decide them, and nothing is tried past the one element of a type: the signature of a `where` function
    ALocalSignature,
    /// a look-up's try, in which comparisons alone solve, and invert no eliminator
    ATry,
}

/// Why a term has its last word.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Ending {
    /// its text has ended
    #[default]
    Text,
    /// its entry is to be bound over its blanks
    Bound,
    /// a term that has another in reserve has been read: what could only refuse waits on
    Tried,
    /// the entry's tactic is about to match it: what could only refuse waits for that
    Matching,
    /// as `Matching`, but only look-ups and forms wait, and no check
    Joining,
    /// the entry's tactic has found all that it will
    Matched,
    /// the entry's call is not made, or has given no term
    Dropped,
    /// another word, which cannot come first, may tell what it goes by
    TooSoon,
}

pub struct Trial {
    mark: Mark,
    frozen: Frozen,
    tried: [u32; 2],
    tries: u32,
    floor: u32,
    units: u32,
    failed: usize,
    run: Run,
    woken: [VecDeque<u32>; 2],
    told: crate::told::Mark,
    lifts: crate::lift::Mark,
    levels: [usize; 4],
    matches: [usize; 7],
    faces: usize,
    tasks: [usize; 5],
    read: [usize; 2],
    left: [usize; 2],
}

/// Whether a comparison or a term still waited in a trial when it was dropped. Then the trial's yes is no yes.
#[must_use]
pub struct Left(bool);

/// Why it does not count what a trial has left.
pub enum Because {
    /// nothing is taken from the trial but a refusal
    ItsNoAlone,
    /// the same text is read, or the same pair is compared, outside the trial
    AskedAgain,
    /// what is taken from it goes to the kernel
    TheKernelIsAsked,
}

impl Left {
    pub fn is_nothing(&self) -> bool {
        !self.0
    }

    pub fn does_not_count(self, _: Because) {}
}

impl El<'_, '_> {
    /// Whether the blank or level was made before the mark, or one that was has come to name it.
    pub fn is_older(&self, mark: Mark, on: On) -> bool {
        self.m.age(on.opening()) < mark.blanks + mark.levels
    }

    /// Whether it was made before the mark, or for a part of one that was: the text since the mark has not left it open.
    pub fn born_before(&self, mark: Mark, on: On) -> bool {
        match self.w.part_of.get(&on).copied().unwrap_or(on) {
            On::Blank(b) => b.0 < mark.blanks,
            On::Level(p) => p - FIRST_BLANK < mark.levels,
        }
    }

    /// `new` was made for a part of `old`.
    pub fn inherit_age(&mut self, new: On, old: On) {
        let first = self.w.part_of.get(&old).copied().unwrap_or(old);
        self.w.part_of.insert(new, first);
        let age = self.m.age(old.opening());
        self.m.is_as_old_as(new.opening(), age);
    }

    pub fn mark(&self) -> Mark {
        Mark {
            jobs: self.w.jobs.len() as u32,
            but: (0, 0),
            resumed: self.w.resumed.len() as u32,
            blanks: self.m.blanks_made()[0],
            levels: self.w.level_origins.len() as u32,
        }
    }

    /// The job was posted by text that has been read since the mark, and was not waiting then.
    fn covers(&self, mark: Mark, job: &Job) -> bool {
        let at = |k: u32| Some((k, self.w.resumed.get(k as usize)?));
        let mut resumed = std::iter::successors(at(job.resumed), |it| at(it.1.1));
        let since = resumed
            .clone()
            .map(|it| it.1.0)
            .filter(|&it| it >= mark.jobs);
        job.posted >= mark.jobs.max(self.w.floor)
            && !(mark.but.0..mark.but.1).contains(&since.min().unwrap_or(job.posted))
            && !resumed.any(|(k, it)| it.0 < mark.jobs && mark.resumed <= k)
    }

    /// The jobs among `all` that wait and that the mark covers, in the order of posting.
    fn jobs_under(&self, mark: Mark, all: impl Iterator<Item = u32>) -> Vec<u32> {
        let job = |k: u32| &self.w.jobs[k as usize];
        let waits = |&k: &u32| !matches!(job(k).work, Work::Done) && self.covers(mark, job(k));
        let mut found = Vec::from_iter(all.filter(waits));
        found.sort_unstable_by_key(|&k| (job(k).posted, k));
        found
    }

    fn waiting_since(&self, mark: Mark) -> Vec<u32> {
        self.jobs_under(mark, mark.jobs..self.w.jobs.len() as u32)
    }

    /// What waits is given the means of this stage. `true`: something was solved.
    fn offer(&mut self, stage: Stage, mark: Mark) -> Res<bool> {
        let before = self.progress();
        self.w.stage = stage;
        if stage == Stage::One {
            let new = replace(&mut self.w.units, self.m.blanks_made()[0])..self.w.units;
            let all = take(&mut self.w.frozen_units)
                .into_iter()
                .chain(new.map(BlankId));
            all.for_each(|b| self.its_one_element(b));
        }
        let mut all = take(&mut self.w.due[stage as usize]);
        let now = |k: &mut u32| self.covers(mark, &self.w.jobs[*k as usize]);
        let now = Vec::from_iter(all.extract_if(.., now));
        self.w.due[stage as usize] = all;
        for job in self.jobs_under(mark, now.into_iter()) {
            self.take_up(job, stage, When::Ready)?;
            self.settle()?;
        }
        self.settle()?;
        Ok(self.progress() != before)
    }

    /// For the words of a refusal: the comparisons that wait since the mark are given the first means of a horizon. No text is read.
    pub(crate) fn settle_for_words(&mut self, mark: Mark) {
        let outer = (
            take(&mut self.w.walks),
            replace(&mut self.w.stage, Stage::Horizon),
        );
        self.unless_it_stops(|el| {
            _ = el.run_woken();
            for job in el.waiting_since(mark) {
                if let Work::Unify(_) = el.w.jobs[job as usize].work {
                    _ = (el.take_up(job, Stage::Horizon, When::Ready))
                        .and_then(|()| el.run_woken());
                }
            }
        });
        (self.w.walks, self.w.stage) = outer;
    }

    /// A blank at a type with one element is solved; one whose type is open is asked again when that moves.
    pub(crate) fn its_one_element(&mut self, b: BlankId) {
        self.m.meter.walk(1);
        if self.is_open(b) && self.role(b) == Role::Frozen {
            self.w.frozen_units.push(b);
        }
        if self.is_open(b) && matches!(self.role(b), Role::Free | Role::Instance) {
            if let Some(on) = self.shows_a_level(b) {
                self.post(Work::Unit(b), NO_RUN, &[on], Blocked::TypeNotKnown);
                return;
            }
            let began = self.m.meter.steps();
            self.unwatched(|el| unify::give_unit(el, b));
            self.did(antt_tree::made::Doing::OneElement, Some(b), began, None);
            let (depth, ty) = (self.m.row(b).cx.depth, self.m.row(b).ty);
            if self.is_open(b)
                && ty.meta()
                // (η gives no element where an empty type stands)
                && self.m.by_spelling(|m| m.is_read(depth, ty)) != conv::Reads::Yes
                && let Some(on) = self.first_open(ty)
            {
                self.post(Work::Unit(b), NO_RUN, &[on], Blocked::TypeNotKnown);
            }
        }
    }

    /// All that is forced is solved. At the end of a text the terms that it has posted since the mark have their last words.
    pub fn horizon(&mut self, mark: Mark, ends: Ends) -> Res {
        let outer = (take(&mut self.w.walks), self.w.stage);
        let done = self.horizon_of(mark, ends);
        (self.w.walks, self.w.stage) = outer;
        done
    }

    /// Whether the comparisons since the mark hold with the means of a text that goes on. No blank is given its one element.
    pub fn hold_with_all_means(&mut self, mark: Mark) -> Res<bool> {
        let all = self.m.blanks_made()[0];
        let outer = (self.w.stage, replace(&mut self.w.units, all));
        let mut more: Res<bool> = Ok(true);
        while let Ok(true) = more {
            let mut stages = STAGES.into_iter().filter(|&s| s <= Stage::Invert);
            more = stages.try_fold(false, |more, stage| Ok(self.offer(stage, mark)? | more));
        }
        (self.w.stage, self.w.units) = outer;
        more?;
        self.take_failures()?;
        Ok(self.still_waiting(mark).is_empty())
    }

    /// In the run that finds what would fit the blanks that are left open: one guess. `true`: it has solved something.
    pub fn guess(&mut self) -> Res<bool> {
        let open = |b: &BlankId| self.guessing && self.is_open(*b);
        let open = Vec::from_iter((0..self.m.blanks_made()[0]).map(BlankId).filter(open));
        // (the arguments of two calls may be calls that wait in their turn)
        let (mut asked, deeper, mut wholes) = (0, [Guess::Calls; 8], Set::default());
        // (blanks that a rule has made and given up again are no progress)
        let progress = |el: &mut Self| {
            el.wake_solved();
            el.w.moved.len()
        };
        for how in deeper.into_iter().chain([Guess::Cases, Guess::Places]) {
            let (before, mut all) = (progress(self), self.waiting_since(Mark::default()));
            if let Guess::Calls = how {
                let from = replace(&mut asked, self.w.jobs.len() as u32);
                all.retain(|&job| job >= from);
            }
            for job in all {
                let Job {
                    work: Work::Unify(Problem::Pair(part)),
                    site,
                    ..
                } = self.w.jobs[job as usize]
                else {
                    continue;
                };
                // (the parts of one comparison ask for its calls once)
                let whole = unify::as_it_was_asked(self, part);
                if matches!(how, Guess::Calls) && !wholes.insert((whole.depth, whole.a, whole.b)) {
                    continue;
                }
                for pair in unify::guessed(self, part, how) {
                    let site = self.w.sites[site as usize].clone();
                    if !matches!(self.compare_pair(pair, site, false)?, Compared::Held) {
                        break;
                    }
                }
            }
            if progress(self) != before {
                self.told.guessed.extend(open);
                return Ok(true);
            }
        }
        // (no comparison waits for an argument that is not read)
        let before = progress(self);
        for (whole, site) in take(&mut self.told.compared) {
            for pair in unify::arguments_of_calls(self, whole) {
                if !matches!(
                    self.compare_pair(pair, site.clone(), false)?,
                    Compared::Held
                ) {
                    break;
                }
            }
        }
        let moved = progress(self) != before;
        self.told.guessed.extend(open.into_iter().filter(|_| moved));
        Ok(moved)
    }

    /// Takes the comparisons that have failed, as one refusal in the order of the text.
    pub(crate) fn take_failures(&mut self) -> Res {
        match self.w.failed.len() == self.w.failed_before {
            true => Ok(()),
            false => Err(self.in_their_places(Vec::new())),
        }
    }

    /// In the run for words comparisons that have failed in a body that nothing reads wait for those of the other bodies. So does, in any
    /// run, the first call that is refused `for_a_hole` in a case: the later cases' holes are met.
    pub(crate) fn reads_on_past(&mut self, no: Finding, unread: bool, for_a_hole: bool) -> Res {
        let late = no.is_late() && no.also.iter().all(Finding::is_late);
        if !((late && self.wording || for_a_hole) && unread && self.w.tries == 0) {
            return Err(no);
        }
        let before = &self.w.failed[self.w.failed_before..];
        if late || before.iter().all(Finding::is_late) {
            self.w.failed.push(no);
        }
        Ok(())
    }

    /// For words: it is told beside the refusal that is under way.
    pub(crate) fn fails_too(&mut self, no: Option<Finding>) {
        (self.w.failed).extend(no.filter(crate::drive::blames_the_text));
    }

    /// The refusal that ends the run, among the comparisons that have failed, or that fail if they are taken up now.
    pub(crate) fn with_what_failed(&mut self, no: Finding) -> Res {
        if self.wording && crate::drive::blames_the_text(&no) && !self.m.has_forgotten() {
            self.settle_for_words(Mark::default());
        }
        Err(self.in_their_places(no.each_alone()))
    }

    /// Merges the failures since `failed_before` into `all` in the order of the text, one for a place. A comparison that failed late is
    /// left out where its place overlaps a refusal's.
    fn in_their_places(&mut self, mut all: Vec<Finding>) -> Finding {
        let failed = self.w.failed.split_off(self.w.failed_before).into_iter();
        let mut failed = Vec::from_iter(failed.flat_map(Finding::each_alone));
        let refused = all.iter().chain(&failed).filter(|it| !it.is_late());
        let refused = Vec::from_iter(refused.map(|it| it.at));
        let apart = |a: Place, b: Place| a.end <= b.start || b.end <= a.start;
        failed.retain(|it| !it.is_late() || refused.iter().all(|&no| apart(it.at, no)));
        failed.sort_by_key(|it| it.at);
        for it in failed {
            let before = |no: &Finding| no.at.end <= it.at.start || no.at <= it.at;
            if !all.iter().any(|no| no.at == it.at) {
                all.insert(all.iter().rposition(before).map_or(0, |k| k + 1), it);
            }
        }
        let first = all.remove(0);
        first.and_also(all)
    }

    fn horizon_of(&mut self, mark: Mark, ends: Ends) -> Res {
        self.settle()?;
        let last = match ends {
            Ends::TheText | Ends::TheWhole | Ends::ALocalSignature => Some(Ending::Text),
            Ends::AnEntry(why) => Some(why),
            _ => None,
        };
        let whose = match ends {
            Ends::ItsOwn | Ends::AnEntry(_) => mark,
            _ => Mark::default(),
        };
        'again: loop {
            self.take_failures()?;
            if self.w.live == 0 && self.nothing_open() {
                unify::contract(self);
                return Ok(());
            }
            let stages = STAGES.into_iter();
            let upto = match ends {
                Ends::ATry => Stage::Horizon,
                Ends::ALocalSignature => Stage::One,
                Ends::ForLater | Ends::ItsOwn => Stage::Invert,
                _ => Stage::Last,
            };
            for stage in stages.filter(|&s| s <= upto) {
                if self.offer(stage, whose)? {
                    continue 'again;
                }
            }
            self.w.stage = Stage::Walk;
            self.take_failures()?;
            let laws = ends == Ends::TheWhole && self.unifier.spoke <= mark.jobs;
            if !last.map_or(Ok(false), |why| self.a_last_word(mark, why, laws))? {
                return Ok(());
            }
        }
    }

    /// A type in a `data` or `record` declaration or a block's parameters has been read: a term that waits in it has its last word, but in a call, a check, a
    /// `let` or a form, which go on.
    pub fn type_ends(&mut self, cx: Cx, mark: Mark) -> Res {
        let function = matches!(
            self.tree[self.has_the_levels(cx)].kind,
            DeclKind::Function { .. } | DeclKind::Open { .. }
        );
        let (here, goes_on) = (
            self.ambient(cx),
            self.now.around > 0 || self.now.began.is_some(),
        );
        if goes_on || (function || here.in_a_form) && here.header == 0 {
            return Ok(());
        }
        self.settle()?;
        if here.header != 0 && self.w.live > 0 {
            self.horizon(mark, Ends::ForNow)?;
        }
        while self.w.live > 0 && self.a_last_word(mark, Ending::Text, false)? {}
        self.take_failures()
    }

    pub fn what_stands_around(&self) -> Around {
        let now = self.now;
        (now.around, self.w.checks.len(), now.began.is_some())
    }

    /// A part of a type under a face that splits has been read: nothing later tells a term that waits its type, since each branch could
    /// tell another. `now`: it refuses at once.
    pub fn part_ends(&mut self, mark: Mark, now: bool) -> Res {
        let here = self.what_stands_around();
        let Some((at, before, _)) = self.now.branch.filter(|it| it.2 == here) else {
            return Ok(());
        };
        self.settle()?;
        while self.w.live > 0 {
            let all = self.jobs_under(mark, self.w.due[Stage::Walk as usize].iter().copied());
            let waits = |k: u32| {
                let job = &self.w.jobs[k as usize];
                let (Work::Term(it), on) = (&job.work, self.w.ons[job.on.0 as usize]) else {
                    return None;
                };
                let own = matches!(self.cause_of(on), On::Blank(b) if b.0 >= before);
                let speaks = if it.mute { Speaks::Refuses } else { it.speaks };
                let stands = self.role(it.stand_in) == Role::StandIn && it.overdue.is_none();
                (own && stands && !self.hangs_on_a_hole(on)).then_some((speaks, k))
            };
            match all.into_iter().filter_map(waits).min() {
                Some((Speaks::Refuses, k)) if !now => {
                    if let Work::Term(it) = &mut self.w.jobs[k as usize].work {
                        it.overdue = Some(at);
                    }
                }
                Some((speaks, _)) if speaks <= Speaks::Refuses => {
                    if !self.a_last_word(mark, Ending::Text, false)? {
                        break;
                    }
                }
                _ => break,
            }
        }
        self.take_failures()
    }

    /// Something older than the mark for which a form since then waits.
    pub fn a_form_waits_for(&self, mark: Mark) -> Option<On> {
        let all = self.jobs_under(mark, self.w.due[Stage::Walk as usize].iter().copied());
        all.into_iter()
            .find_map(|k| match &self.w.jobs[k as usize] {
                Job {
                    work: Work::Term(it),
                    on,
                    ..
                } if (self.lifts.forms_that_wait.iter()).any(|form| form.0 == it.stand_in) => {
                    Some(self.cause_of(self.w.ons[on.0 as usize]))
                        .filter(|&on| self.born_before(mark, on))
                }
                _ => None,
            })
    }

    /// The horizon of what was posted between the first two marks, or since the third.
    pub fn horizon_between(&mut self, [from, to, since]: [Mark; 3], ends: Ends) -> Res {
        let but = (to.jobs, since.jobs);
        self.horizon(Mark { but, ..from }, ends)
    }

    /// The first term that waits, of those posted since the mark, has its last word. `false`: there is none.
    /// `laws`: if there is none, or it is a look-up that still waits, which can only refuse, split blanks take their laws first.
    pub fn a_last_word(&mut self, mark: Mark, why: Ending, laws: bool) -> Res<bool> {
        let (jobs, terms) = (&self.w.jobs, &mut self.w.due[Stage::Walk as usize]);
        let from = terms.partition_point(|&k| k < mark.jobs);
        let done = |k: &mut u32| matches!(jobs[*k as usize].work, Work::Done);
        terms.extract_if(from.., done).for_each(drop);
        let frozen = |job: &Job| match self.w.ons[job.on.0 as usize] {
            On::Blank(b) => self.m.is_frozen(b),
            On::Level(p) => self.m.level_is_frozen(p),
        };
        // (what waits for what a trial has frozen waits until the trial is kept)
        let silent = |job: &Job, it: &Later| {
            let text = self.w.texts.get(job.site as usize).copied().flatten();
            let cx = self.w.sites[job.site as usize].cx;
            let older = |on| self.is_older(mark, self.cause_of(on));
            it.speaks == Speaks::Never
                || why == Ending::Matched
                    && it.speaks >= Speaks::Refuses
                    && older(self.w.ons[job.on.0 as usize])
                || why != Ending::Tried && frozen(job)
                || it.speaks != Speaks::AsThingsStand
                    && self.waits_in_vain(self.w.ons[job.on.0 as usize], text, Some(cx))
        };
        let each = |&k: &u32| match &jobs[k as usize] {
            job @ Job {
                work: Work::Term(it),
                ..
            } if !silent(job, it) && self.covers(mark, job) => {
                let at = self.w.sites[job.site as usize].at;
                let speaks = if it.mute { Speaks::Refuses } else { it.speaks };
                Some((speaks, at.start, job.posted, k))
            }
            _ => None,
        };
        let terms = &self.w.due[Stage::Walk as usize][from..];
        let ready = Vec::from_iter(terms.iter().filter_map(each));
        let heard = |it: &(Speaks, _, _, _)| match why {
            _ if it.0 == Speaks::WhenAllHasEnded => why == Ending::Text,
            Ending::Tried | Ending::Matching => it.0 < Speaks::AfterItsText,
            Ending::Joining => it.0 <= Speaks::Refuses,
            _ => true,
        };
        let mut ready = Vec::from_iter(ready.into_iter().filter(heard));
        ready.sort_unstable();
        // (the look at all that wait, here and for older text)
        (self.m.meter).walk(self.w.due[Stage::Walk as usize].len() as u64);
        let refuses = |it: &(Speaks, _, _, u32)| {
            let work = replace(&mut self.w.jobs[it.3 as usize].work, Work::Done);
            let so = matches!(&work, Work::Term(it)
                if self.role(it.stand_in) == Role::Instance && self.open_in(&it.until).is_some());
            self.w.jobs[it.3 as usize].work = work;
            so
        };
        if laws && ready.first().is_none_or(refuses) && unify::give_laws(self, mark, false)? {
            return Ok(true);
        }
        let says = |it: &(Speaks, _, _, _)| it.0 == Speaks::OfItsType;
        if self.guessing && !ready.first().is_some_and(says) && self.guess()? {
            return Ok(true);
        }
        if ready.is_empty() {
            return Ok(false);
        }
        let (first, ring) = self.is_told_by_none(&ready);
        let (speaks, .., mut job) = ready[first];
        let stands = !matches!(why, Ending::Matching | Ending::Joining | Ending::Dropped)
            && speaks != Speaks::WhenAllHasEnded;
        let why = match stands && (ring || self.older_text_may_tell(mark, job)) {
            true => Ending::TooSoon,
            false => why,
        };
        // (a look-up that waits for no check names what to write; so does a constructor that waits for the same)
        if self.wording && speaks == Speaks::Refuses && why == Ending::Text {
            let on = |k: u32| self.w.ons[self.w.jobs[k as usize].on.0 as usize];
            let at = self.w.sites[self.w.jobs[job as usize].site as usize].at;
            let con = |t| self.tree.at(t).start == at.start && matches!(self.tree[t], Text::Con(_));
            let con = (0..self.tree.tms()).map(TmId::new).any(con);
            let leads =
                |it: &&(Speaks, _, _, u32)| match (&self.w.jobs[it.3 as usize].work, on(it.3)) {
                    (Work::Term(later), On::Blank(b)) => {
                        (self.role(later.stand_in), self.role(b)) == (Role::Instance, Role::Free)
                            && !(con && on(job) == On::Blank(b))
                    }
                    _ => false,
                };
            job = ready.iter().filter(leads).min().map_or(job, |it| it.3);
        }
        if let Work::Term(it) = &self.w.jobs[job as usize].work
            && let (Speaks::OfItsType, &Until::Head(ty)) = (speaks, &it.until)
            && !self.is_an_applied_blank(ty)
            && let Work::Term(it) = &mut self.w.jobs[job as usize].work
        {
            // (of a type that is stuck on a blank a term says nothing)
            it.mute = true;
            return Ok(true);
        }
        self.w.ending = why;
        self.take_up(job, Stage::Walk, When::Last)?;
        self.settle().map(|()| true)
    }

    /// Of these, the first goes after each that may tell what it sees: by its term, or, unless it is a call with lists alone, by what is open in its type. One that could only
    /// refuse hands that on to what it waits for. In a ring a call that matches speaks first; `true`: all go by the hypotheses, so none can.
    fn is_told_by_none(&mut self, ready: &[(Speaks, u32, u32, u32)]) -> (usize, bool) {
        if ready[0].0 >= Speaks::Refuses || ready.get(1).is_none_or(|it| it.0 >= Speaks::Refuses) {
            return (0, false);
        }
        let mut tells = Vec::new();
        for it in ready {
            let Work::Term(later) = &self.w.jobs[it.3 as usize].work else {
                unreachable!("a term")
            };
            let (b, sees) = (later.stand_in, later.sees.clone());
            let mut all = vec![On::Blank(b)];
            // (it says what that must be)
            let on = self.w.ons[self.w.jobs[it.3 as usize].on.0 as usize];
            all.extend((it.0 == Speaks::OfItsType).then_some(on));
            let text = self.w.texts[self.w.jobs[it.3 as usize].site as usize];
            if !text.is_some_and(|t| self.is_a_call_with_lists_alone(t)) {
                self.open_in_value(self.m.row(b).ty, &mut all);
            }
            tells.push((all, sees));
        }
        let tellers = |el: &mut Self, at: usize| {
            let job = &el.w.jobs[ready[at].3 as usize];
            // (text that is dropped makes no other speak)
            let sees = tells[at].1.clone().filter(|_| job.chosen == NONE);
            let mut work = el.w.ons[job.on.0 as usize..job.on.1 as usize].to_vec();
            let (all, works) = sees.map(|it| it(el)).unwrap_or_default();
            work.extend(all);
            let mut seen = antt_values::Set::default();
            while let Some(on) = work.pop() {
                el.m.meter.walk(1);
                if let (true, On::Blank(b)) = (seen.insert(on), on) {
                    work.extend(el.waits_for(b).unwrap_or_default());
                }
            }
            (el.m.meter).walk(tells.iter().map(|it| it.0.len() as u64).sum());
            let told = |&k: &usize| k != at && tells[k].0.iter().any(|on| seen.contains(on));
            (Vec::from_iter((0..tells.len()).rev().filter(told)), works)
        };
        // (the rings in the order in which they close: of each term on the way its tellers, and the earliest on the way that it leads to)
        let (mut way, mut open, mut met) = (Vec::new(), Vec::new(), vec![None; ready.len()]);
        let (mut next, mut works) = (Some(0), vec![false; ready.len()]);
        loop {
            if let Some(at) = next.take() {
                met[at] = Some(open.len());
                let left;
                (left, works[at]) = tellers(self, at);
                way.push((left, open.len(), open.len()));
                open.push(at);
            }
            let (left, own, least) = way.last_mut().expect("the first speaks");
            if let Some(k) = left.pop() {
                match met[k] {
                    Some(place) => *least = place.min(*least),
                    None => next = Some(k),
                }
                continue;
            }
            let (own, least) = (*own, *least);
            way.pop();
            if let (Some(outer), true) = (way.last_mut(), least < own) {
                outer.2 = least.min(outer.2);
                continue;
            }
            let ring = open.split_off(own);
            ring.iter().for_each(|&k| met[k] = Some(usize::MAX));
            let upto = |most| Vec::from_iter(ring.iter().copied().filter(|&k| ready[k].0 <= most));
            let mut speaks = upto(Speaks::ByWhatIsKnown);
            // (it may yet give a term, which a call that goes by the hypotheses is not to pass over)
            if speaks.is_empty() {
                speaks = upto(Speaks::AfterItsText);
                speaks.retain(|&k| works[k] || ready[0].0 >= Speaks::ByWhatIsKnown);
            }
            let passes = |k: usize| ready[k].0 >= Speaks::ByWhatIsKnown;
            let last = |&k: &usize| (passes(k), tells[k].1.is_none(), k);
            if let Some(it) = speaks.iter().copied().min_by_key(last) {
                return (it, ready[it].0 == Speaks::ByWhatIsKnown && speaks.len() > 1);
            }
        }
    }

    /// The job is a call that goes by the hypotheses and waits for something older than the mark, and so does a term that may still speak and does not wait for the
    /// work in hand.
    fn older_text_may_tell(&self, mark: Mark, job: u32) -> bool {
        let on = |it: &Job| self.cause_of(self.w.ons[it.on.0 as usize]);
        let in_hand = |on| match on {
            On::Blank(b) if let By::Job(it) = self.origin(b).by => {
                it == job || matches!(self.w.jobs[it as usize].work, Work::Done)
            }
            _ => false,
        };
        let tells = |&k: &u32| match &self.w.jobs[k as usize] {
            it @ Job {
                work: Work::Term(term),
                ..
            } => term.speaks < Speaks::Refuses && !self.covers(mark, it) && !in_hand(on(it)),
            _ => false,
        };
        let it = &self.w.jobs[job as usize];
        matches!(&it.work, Work::Term(it) if it.speaks == Speaks::ByWhatIsKnown)
            && self.is_older(mark, on(it))
            && self.w.due[Stage::Walk as usize].iter().any(tells)
    }

    pub fn is_an_applied_blank(&mut self, ty: Val) -> bool {
        let ty = self.m.former(ty);
        let head = match self.m.view(ty) {
            View::App(head, _) => self.m.view(head),
            it => it,
        };
        matches!(head, View::Blank(b, _) if self.role(b) == Role::Free)
    }

    /// The comparisons that still wait: what (`Err`: two levels), where, why, for what, what stands for their run's term, and whose rule
    /// asked.
    pub fn still_waiting(
        &self,
        mark: Mark,
    ) -> Vec<(
        Result<Problem, [Level; 2]>,
        Site,
        Blocked,
        Vec<On>,
        (Option<BlankId>, Option<antt_tree::syntax::TmId>),
    )> {
        let each = |k: u32| {
            let job = &self.w.jobs[k as usize];
            let what = match job.work {
                Work::Unify(problem) => Ok(problem),
                Work::Levels(a, b) => Err([a, b]),
                _ => return None,
            };
            let on = self.w.ons[job.on.0 as usize..job.on.1 as usize].to_vec();
            let stood = self.w.runs[job.run.0 as usize].stood.map(|it| it.0);
            let site = self.w.sites[job.site as usize].clone();
            Some((
                what,
                site,
                job.why,
                on,
                (stood, self.w.texts[job.site as usize]),
            ))
        };
        self.waiting_since(mark)
            .into_iter()
            .filter_map(each)
            .collect()
    }

    pub fn a_call_waits_between(&self, from: Mark, to: Mark) -> bool {
        let text = |k: u32| *self.w.texts.get(self.w.jobs[k as usize].site as usize)?;
        let mut all = self.jobs_under(from, from.jobs..to.jobs).into_iter();
        all.any(|k| text(k).is_some_and(|t| self.calls_a_tactic(t)))
    }

    pub fn nothing_waits_since(&self, mark: Mark) -> bool {
        let unit = |&k: &u32| matches!(self.w.jobs[k as usize].work, Work::Unit(_));
        self.waiting_since(mark).iter().all(unit)
    }

    pub fn level_origin(&self, p: u32) -> (Place, LevelOrigin) {
        let it = self.w.level_origins[(p - FIRST_BLANK) as usize];
        (it.0, it.1)
    }

    /// Work that is kept or dropped whole. Until then no older blank or level is solved.
    pub fn begin_trial(&mut self) -> Trial {
        self.wake_solved();
        Trial {
            mark: self.mark(),
            frozen: self.m.freeze(),
            tried: replace(&mut self.w.tried, self.m.frozen_below()),
            tries: replace(&mut self.w.tries, 1),
            floor: replace(&mut self.w.floor, self.w.jobs.len() as u32),
            units: replace(&mut self.w.units, self.m.blanks_made()[0]),
            failed: replace(&mut self.w.failed_before, self.w.failed.len()),
            run: self.open_run(Reads::EachPart),
            woken: [&mut self.w.woken, &mut self.w.woken_terms].map(take),
            told: self.told.mark(),
            lifts: self.lifts_mark(),
            levels: self.levels.mark(),
            matches: self.matches.mark(),
            faces: self.faces.mark(),
            tasks: self.tasks.mark(),
            read: self.read.mark(),
            left: [self.unifier.left_apart.len(), self.unifier.calls.len()],
        }
    }

    /// A trial of text whose term, if it is kept, is read as the text around is.
    pub fn begin_trial_in_place(&mut self) -> Trial {
        let (reads, trial) = (self.reads(), self.begin_trial());
        (self.w.runs[self.w.run.0 as usize].reads, self.w.tries) = (reads, trial.tries);
        trial
    }

    /// A trial of text whose first reading stands: outside a try, what the kernel repeats is left as it was then.
    pub fn begin_second_reading(&mut self) -> Trial {
        let trial = self.begin_trial();
        self.w.tries += u32::from(trial.tries != 1);
        trial
    }

    fn end_trial(&mut self, trial: Trial) {
        self.w.run = trial.run;
        self.m.thaw(trial.frozen);
        self.w.tried = trial.tried;
        self.w.failed_before = trial.failed;
        (self.w.tries, self.w.floor, self.w.units) = (trial.tries, trial.floor, trial.units);
        let [mut woken, mut terms] = trial.woken;
        self.w.woken.append(&mut woken);
        self.w.woken_terms.append(&mut terms);
    }

    /// What the trial has made and solved stays. What still waits in it guards the run around, and is run again.
    pub fn keep_trial(&mut self, trial: Trial) -> Res {
        let (inner, outer) = (self.w.run, trial.run);
        for k in trial.mark.jobs..self.w.jobs.len() as u32 {
            if let Work::Done = self.w.jobs[k as usize].work {
                continue;
            }
            let job = &mut self.w.jobs[k as usize];
            if job.run == inner {
                let row = &mut self.w.runs[outer.0 as usize];
                row.waiting += 1;
                (job.run, job.next) = (outer, replace(&mut row.jobs, k));
            }
            let again = !matches!(job.work, Work::Term(_));
            if again && !replace(&mut job.queued, true) {
                self.w.woken.push_back(k);
            }
        }
        self.end_trial(trial);
        self.settle()
    }

    /// The terms that have been woken so far are taken up after `f`: calls that one solution wakes are made in turn,
    /// each with the terms of those before it. Those that were posted between the two marks, by the call's own text, are not put off.
    pub fn before_the_woken<T>(
        &mut self,
        [from, to]: [Mark; 2],
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        self.wake_solved();
        let own = |&k: &u32| (from.jobs..to.jobs).contains(&self.w.jobs[k as usize].posted);
        let (own, mut earlier): (VecDeque<_>, _) =
            self.w.woken_terms.iter().copied().partition(own);
        self.w.woken_terms = own;
        let found = f(self);
        earlier.append(&mut self.w.woken_terms);
        self.w.woken_terms = earlier;
        found
    }

    /// Asked first thing by a term that has its last word.
    pub fn ending(&self) -> Ending {
        self.w.ending
    }

    /// Inside a trial whose refusal may be dropped.
    pub fn is_trying(&self) -> bool {
        self.w.tries > 0
    }

    /// Inside a trial, but not in a second reading that began outside one.
    pub fn is_in_a_try(&self) -> bool {
        self.w.tries == 1
    }

    pub fn nothing_waits(&self) -> bool {
        self.w.live == 0
    }

    /// The term that is to fill the blank, if it still waits, has its last word.
    pub fn its_last_word(&mut self, b: BlankId, why: Ending) -> Res {
        (self.m.meter).walk(self.w.due[Stage::Walk as usize].len() as u64);
        if let By::Job(job) = self.origin(b).by
            && self.w.jobs[job as usize].posted >= self.w.floor
        {
            let begun = Mark {
                jobs: self.w.jobs[job as usize].posted,
                resumed: NONE,
                blanks: self.m.age(Ok(b)),
                ..Mark::default()
            };
            self.w.ending = match why == Ending::Text && self.older_text_may_tell(begun, job) {
                true => Ending::TooSoon,
                false => why,
            };
            self.take_up(job, Stage::Walk, When::Last)?;
        }
        self.settle()
    }

    /// What was to fill the blank is not done.
    pub fn drop_filling(&mut self, b: BlankId) {
        let origin = &mut self.w.origins[self.m.row(b).origin as usize];
        let mut next = match replace(&mut origin.by, By::Nothing) {
            By::Run(run) => self.w.runs[run.0 as usize].jobs,
            By::Job(job) => return self.give_job_up(job),
            By::Nothing => NONE,
        };
        while next != NONE {
            self.give_job_up(next);
            next = self.w.jobs[next as usize].next;
        }
    }

    /// The job is never taken up.
    fn drop_job(&mut self, job: u32) {
        let work = replace(&mut self.w.jobs[job as usize].work, Work::Done);
        self.w.live -= u32::from(!matches!(work, Work::Done | Work::Unit(_)));
    }

    /// A pair that holds as it stands, compared for what it may solve. It guards nothing, and its jobs are dropped if nothing was solved.
    pub fn compare_to_solve(&mut self, pair: unify::Pair, site: Site) -> Res {
        let (before, run) = (self.mark().jobs, replace(&mut self.w.run, NO_RUN));
        let (moves, found) = (self.progress(), self.compare_pair(pair, site, false));
        self.w.run = run;
        if self.progress() == moves {
            (before..self.mark().jobs).for_each(|job| self.drop_job(job));
        }
        found.map(drop)
    }

    /// Some term that waits can be read as things stand.
    pub fn a_term_waits_by_choice(&self) -> bool {
        let by_choice = |&k: &u32| matches!(&self.w.jobs[k as usize].work, Work::Term(it) if it.speaks == Speaks::AsThingsStand);
        self.w.due[Stage::Walk as usize].iter().any(by_choice)
    }

    /// The term for which it stands can be read as things stand.
    pub fn can_only_refuse(&self, b: BlankId) -> bool {
        matches!(self.origin(b).by, By::Job(job)
            if matches!(&self.w.jobs[job as usize].work, Work::Term(it) if it.speaks >= Speaks::Refuses))
    }

    pub fn waits_by_choice(&self, b: BlankId) -> bool {
        let By::Job(job) = self.origin(b).by else {
            return false;
        };
        matches!(&self.w.jobs[job as usize].work, Work::Term(it) if it.speaks == Speaks::AsThingsStand)
    }

    /// Drops a job whose work is not undone: the text that waited does not count as read.
    /// (A recursive call has been read, and is owed.)
    fn give_job_up(&mut self, job: u32) {
        let it = &self.w.jobs[job as usize];
        if let Work::Term(later) = &it.work
            && let Some(text) = self.w.texts[it.site as usize]
            && matches!(self.origin(later.stand_in).what, BlankOrigin::StandIn)
            && self.call_behind(later.stand_in).is_none()
        {
            self.mark_lost(text);
        }
        let done = matches!(self.w.jobs[job as usize].work, Work::Done | Work::Unit(_));
        self.w.given_up += usize::from(!done);
        self.drop_job(job);
    }

    pub fn jobs_given_up(&self) -> usize {
        self.w.given_up
    }

    /// These are open, and nothing that stays names them: they are gone, with what waits for them and what would have filled them.
    pub fn give_up(&mut self, all: &[On]) {
        self.wake_solved();
        for &on in all.iter().filter(|_| self.wording) {
            if let On::Blank(b) = on
                && self.is_open(b)
                && self.role(b) == Role::StandIn
                && let Some(&cause) = self.waits_for(b).as_deref().and_then(<[On]>::first)
            {
                self.told.waited_for.insert(b.0, cause);
            }
        }
        for &on in all {
            let mut list = match on {
                On::Blank(b) if self.is_open(b) => {
                    self.w.origins[self.m.row(b).origin as usize].role = Role::Dropped;
                    self.m.give_up_blank(b);
                    self.drop_filling(b);
                    replace(&mut self.m.row_mut(b).waiting, NONE)
                }
                On::Blank(b) => {
                    self.w.origins[self.m.row(b).origin as usize].role = Role::Dropped;
                    NONE
                }
                On::Level(p) if self.m.level_is_open(p) => {
                    let least = self.least_level(p);
                    self.m.give_up_level(p, least);
                    let origin = &mut self.w.level_origins[(p - FIRST_BLANK) as usize];
                    replace(&mut origin.2, NONE)
                }
                _ => NONE,
            };
            while list != NONE {
                let job;
                (job, list) = self.w.links[list as usize];
                self.give_job_up(job);
            }
        }
    }

    /// Nothing of it stays.
    pub fn drop_trial(&mut self, trial: Trial) -> Left {
        let mark = trial.mark;
        self.wake_solved();
        for b in (mark.blanks..self.mark().blanks).map(BlankId) {
            if self.is_open(b) {
                self.origin_mut(b).role = Role::Dropped;
            }
        }
        self.m.give_up([mark.blanks, mark.levels]);
        self.lifts_back_to(trial.lifts);
        self.drop_its_work(trial)
    }

    /// In the run for words: the trial's refusal, if that is told in place of `no`. Then the blanks and items stay that it may name.
    pub fn refusal_of(&mut self, trial: Trial, its: Option<Finding>, no: Finding) -> Finding {
        let left = match its {
            Some(_) => {
                let goals = self.told.goals_since(trial.told);
                let left = self.drop_its_work(trial);
                self.told.hovers.extend(goals);
                left
            }
            None => self.drop_trial(trial),
        };
        left.does_not_count(Because::ItsNoAlone);
        its.unwrap_or(no)
    }

    fn drop_its_work(&mut self, trial: Trial) -> Left {
        let (mark, live) = (trial.mark, self.w.live);
        self.wake_solved();
        self.w.woken.clear();
        self.w.woken_terms.clear();
        for job in mark.jobs..self.mark().jobs {
            let it = &self.w.jobs[job as usize];
            assert!(matches!(it.work, Work::Done) || it.posted >= mark.jobs);
            self.drop_job(job);
        }
        self.w.failed.truncate(self.w.failed_before);
        self.told.back_to(trial.told);
        self.levels.back_to(trial.levels);
        self.matches.back_to(trial.matches);
        self.faces.back_to(trial.faces);
        self.tasks.back_to(trial.tasks);
        self.read.back_to(trial.read);
        self.unifier.left_apart.truncate(trial.left[0]);
        let from = trial.left[1].min(self.unifier.calls.len());
        for (met, _) in self.unifier.calls.drain(from..) {
            self.unifier.met.remove(&[met.a, met.b]);
        }
        self.end_trial(trial);
        Left(self.w.live < live)
    }
}
