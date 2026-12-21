// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rewriting as a rule: `simp`'s rounds rewrite the goal by the list's equations, and what is left is the rule's premise.

use super::Means;
use super::course::{Call, Ended};
use super::fit::Instance;
use super::proof::{Head, Proof};
use super::seeker::Seeker;
use super::table::{Asked, Table};
use crate::added::*;
use crate::lemma::Lemma;
use crate::no::{Part, Res};
use crate::rules::{Fact, Rules, Unfit};
use crate::simp::rounds::Short;
use crate::tc::Tc;
use antt_values::data::any_node;
use antt_values::{Cx, Entry, Name, Node, Set, Sort, Tm, Val};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// The rounds of one rewriting.
const ROUNDS: usize = 64;
/// How many equations, and how many premises that were wanted, a refusal names.
const NAMED: (usize, usize) = (8, 3);
/// The steps in which such a premise is written.
const TO_TELL: u64 = 10_000;

/// What the rewritings of an attempt keep.
#[derive(Default)]
pub struct State {
    /// the search that waits for the rounds
    paused: Option<Paused>,
    /// the equations have been read
    read: bool,
    /// the entries that end in a path and rewrite nothing, with why, and whether they are marked
    unfit: Vec<(usize, Part, bool)>,
    /// those that have fitted their own result
    looped: Vec<usize>,
    /// why goals were left as they stood
    stopped: Vec<(Short, Part)>,
    /// rounds were cut short at the search's count of steps
    cut: bool,
    /// the fits ran out under a premise of an equation
    pub(super) ran_out: bool,
    /// the searches have ended, so no stop is told any more
    pub(super) ended: bool,
    /// the equation, the goal if it is not the call's, and the premise
    wanted: Vec<(usize, Option<Tm>, Tm)>,
    /// what has been looked at for that
    asked: Set<((usize, Val, Val), bool)>,
    /// what the call's goal came to
    left: Option<Val>,
    /// the entries that have rewritten a goal
    applied: Vec<usize>,
    /// those of the search in hand that are no listed terms
    lemmas: Vec<usize>,
    /// a search that rewrites has proved its goal
    pub(super) proved: bool,
}

pub(super) struct Paused {
    table: Table,
    cx: Cx,
    goal: Val,
    place: usize,
    height: u32,
    /// no binder of a goal was entered on the way to the place
    own: bool,
    under_a_face: bool,
    asked: Asked,
}

impl Seeker<'_, '_, '_> {
    /// The rule from what the rounds leave of the goal, if they change it.
    pub(super) fn rewrites(
        &mut self,
        goal: Val,
        (place, height, own): (usize, u32, bool),
    ) -> Res<(Option<Instance>, Asked)> {
        let cx = self.cx;
        if !matches!(self.tc.m.sort_of(cx.depth, goal), Sort::Kan(_)) {
            return Ok((None, Asked::default()));
        }
        let marks = self.rules.marks();
        let clear = (vec![false; marks.0.len()], vec![false; marks.1.len()]);
        self.rules.search.rewriting.paused = Some(Paused {
            table: std::mem::take(&mut self.table),
            cx,
            goal,
            place,
            height,
            own,
            under_a_face: self.rules.under_a_face,
            asked: Asked::default(),
        });
        let mut stopped = None;
        let (came, used) = loop {
            self.rules.put_marks(clear.clone());
            let came = self.rules.rounds_of_their_own(self.tc, cx, goal)?;
            let used = self.rules.marks();
            let (stop, told) = match came {
                Ok(it) => break (Some(it), used),
                Err(Short::Refused(_)) => break (None, used),
                Err(Short::Rounds) => {
                    let rounds = ("rounds", Part::Number(ROUNDS as i128));
                    (Short::Rounds, Part::Form("AfterItsRounds", vec![rounds]))
                }
                Err(Short::Endless(it)) => {
                    let why = ("why", it.part(self.rules));
                    (Short::Endless(it), Part::Form("WouldNeverEnd", vec![why]))
                }
            };
            let again = matches!(stop, Short::Endless(_)) && self.bars(&used.0);
            stopped = stopped.or(Some((stop, told)));
            if !again {
                break (None, used);
            }
        };
        self.rules.put_marks(marks);
        let paused = (self.rules.search.rewriting.paused.take()).expect("it was put back");
        self.table = paused.table;
        let it = &mut self.rules.search.rewriting;
        it.cut |= std::mem::take(&mut self.rules.cut_at_the_count) && !it.ended;
        let changed = came.filter(|it| !it.0.is_empty() && !self.rules.spent);
        let Some((turns, left)) = changed else {
            self.rules.search.rewriting.stops(stopped);
            return Ok((None, paused.asked));
        };
        // (as it is written, with the projections of written records computed)
        let left = self.written(left);
        let left = self.tc.m.eval_in(cx.env, left);
        if goal == self.tc.goal {
            self.rules.search.rewriting.left = Some(left);
        }
        let zero = self.tc.m.level_nat(0);
        let x = self.tc.m.out().var(0);
        let back = self.tc.carried_back(cx, &turns, None, (x, 1));
        // (nobody looks at what the telescope ends in)
        let end = self.tc.mk(Node::Type(zero));
        let from = self.tc.m.out().pi(Name(0), x, end);
        let from = self.tc.m.eval_with(cx.env, &[left], from);
        let mut fitted = self.built((Head::Body(back), from, [true].into()), None);
        if let Some(it) = &mut fitted {
            it.uses = self.served(used);
        }
        Ok((fitted, paused.asked))
    }

    /// Bars the equations that were used and fit their own result. Whether there was one.
    fn bars(&mut self, used: &[bool]) -> bool {
        let had = self.rules.barred.len();
        for n in (0..used.len()).filter(|&n| used[n]) {
            if !self.rules.barred.contains(&n) && self.rules.nests(self.tc, self.cx, n) {
                self.rules.barred.push(n);
                let entry = self.rules.has.equations[n].of.entry;
                self.rules.search.rewriting.looped.push(entry);
            }
        }
        self.rules.barred.len() > had
    }

    /// The listed terms that serve with a rewriting. A lemma that has rewritten has served if the search finds a proof.
    fn served(&mut self, (equations, givens): (Vec<bool>, Vec<bool>)) -> Vec<usize> {
        let (has, listed) = (&self.rules.has, self.listed());
        let mut used = Vec::from_iter((0..listed).filter(|&k| givens[k]));
        for it in (has.equations.iter().zip(equations)).filter_map(|it| it.1.then_some(&it.0.of)) {
            let term = (0..listed).find(|&k| has.givens[k].entry == Some(it.entry));
            used.extend(term.iter().chain(&it.settled_by));
            self.rules.search.rewriting.applied.push(it.entry);
            (self.rules.search.rewriting.lemmas).extend(term.is_none().then_some(it.entry));
        }
        used
    }
}

impl State {
    /// Notes a premise that has no proof, if it can be shown where the call stands; or takes it off, once it has one.
    fn wants(&mut self, tc: &mut Tc, it: (usize, Val, Val), fails: bool) {
        let ((equation, goal, premise), call, here) = (it, tc.goal, tc.cx);
        if !fails && self.wanted.is_empty() || !self.asked.insert((it, fails)) {
            return;
        }
        let write = |tc: &mut Tc| {
            let of = tc.reading(here, goal)?;
            let another = goal != call && tc.reading(here, call) != Some(of);
            Some((another.then_some(of), tc.reading(here, premise)?))
        };
        let Some((of, premise)) = tc.for_a_note(TO_TELL, write).flatten() else {
            return;
        };
        let known = (self.wanted.iter()).position(|it| (it.0, it.2) == (equation, premise));
        match known {
            Some(k) if fails => self.wanted[k].1 = self.wanted[k].1.and(of),
            Some(k) => _ = self.wanted.remove(k),
            None if fails => self.wanted.push((equation, of, premise)),
            None => {}
        }
    }

    fn stops(&mut self, stop: Option<(Short, Part)>) {
        let same = |it: &(Short, Part), stop: &(Short, Part)| match (&it.0, &stop.0) {
            (Short::Endless(one), Short::Endless(other)) => one == other,
            (Short::Rounds, Short::Rounds) => true,
            _ => false,
        };
        let new = |stop: &_| !self.ended && !self.stopped.iter().any(|it| same(it, stop));
        let stop = stop.filter(new);
        self.stopped.extend(stop);
    }
}

/// The rounds that a search has begun ask that search for the premise `ty` of the equation that they try at a place of `cx`.
pub fn premise_of_a_rewriting(tc: &mut Tc, cx: Cx, rules: &mut Rules, ty: Val) -> Res<Option<Val>> {
    let Some(mut paused) = rules.search.rewriting.paused.take() else {
        return Ok(None);
    };
    let depth = paused.cx.depth;
    let binds = |l| matches!(tc.m.entry_at(cx, l), Entry::Var | Entry::Let);
    // (a face may assume something of what was bound since, as at an end of a path, and leave all else as it is)
    let (face, as_it_was) = (
        rules.under_a_face,
        tc.m.outer(cx, depth).env == paused.cx.env,
    );
    let outside =
        as_it_was && !(depth..cx.depth).any(binds) && !rules.kept.written.may_name(tc, ty, depth);
    let (trying, open) = (
        rules.rounds.trying,
        std::mem::take(&mut rules.rounds.left_open),
    );
    rules.under_a_face &= paused.under_a_face || !outside;
    let mut seeker = Seeker::new(tc, rules, if outside { paused.cx } else { cx });
    seeker.table = std::mem::take(&mut paused.table);
    let (at, second) = ((paused.place, paused.height), seeker.rules.rounds.second);
    // (a look that is broken off unwinds through here, and the search that waits needs its table back)
    let came = catch_unwind(AssertUnwindSafe(|| {
        seeker.for_the_rounds(ty, at, &mut paused.asked)
    }));
    // (if it unwound from rounds further in, those have the table)
    let inner = seeker.rules.search.rewriting.paused.take();
    paused.table = inner.map_or(seeker.table, |it| it.table);
    rules.rounds.second = second;
    if rules.rounds.left_open && !second {
        rules.rounds.may_differ(trying);
    }
    rules.rounds.left_open |= open;
    rules.under_a_face = face;
    let (goal, own) = (paused.goal, paused.own && !paused.under_a_face);
    rules.search.rewriting.paused = Some(paused);
    let came = came.unwrap_or_else(|it| resume_unwind(it))?;
    if let Some(equation) = trying.filter(|_| own && as_it_was) {
        (rules.search.rewriting).wants(tc, (equation, goal, ty), came.is_none());
    }
    let used = came.map(|it| rules.search.used_by(it.by));
    rules.tried.extend(used.into_iter().flatten());
    Ok(came.map(|it| it.val))
}

impl Call<'_, '_, '_> {
    /// A search that rewrites has ended.
    pub fn has_rewritten(&mut self, proved: bool) {
        let it = &mut self.rules.search.rewriting;
        let lemmas = std::mem::take(&mut it.lemmas);
        it.proved |= proved;
        let served = |f: &&Fact| proved && lemmas.contains(&f.of.entry);
        (self.rules.has.facts.iter().filter(served)).for_each(|f| f.fitted.set(true));
    }

    /// Sets `rules.rewrites`, if an entry rewrites. Fits by η are held back.
    pub fn begins_to_rewrite(&mut self) -> bool {
        let rules = &mut self.rules;
        if !std::mem::replace(&mut rules.search.rewriting.read, true) {
            let beside = rules.takes_back_from(0);
            let (equations, unfit) = self.tc.equations_of(self.list.kept.clone(), rules);
            rules.puts_at_hand(beside);
            rules.rewrite_by(self.tc, equations);
            let why = |it| match it {
                Unfit::NoEnds => Part::Form("NoEnds", Vec::new()),
                Unfit::LineVaries => Part::Form("LineVaries", Vec::new()),
                Unfit::Bare(_) => Part::Form("BareVariable", Vec::new()),
                Unfit::Unshown(name, under) => {
                    let argument = ("argument", Part::Name(name));
                    Part::Form(
                        "Unshown",
                        vec![argument, ("under_a_binder", Part::Flag(under))],
                    )
                }
            };
            let told = unfit
                .into_iter()
                .map(|it| (it.0.entry, why(it.0.why), it.1));
            rules.search.rewriting.unfit = told.collect();
        } else if !rules.barred.is_empty() {
            // (the rounds forget where nothing fitted while an equation was barred)
            rules.rewrite_by(self.tc, rules.has.equations.to_vec());
        }
        (rules.most_rounds, rules.rounds.second) = (ROUNDS, false);
        (rules.by_eta.held_back, rules.by_eta.wanted) = (true, false);
        let it = &mut rules.search.rewriting;
        (it.ended, it.cut, it.ran_out, it.left) = (false, false, false, None);
        it.stopped.clear();
        it.wanted.clear();
        it.asked.clear();
        rules.barred.clear();
        rules.rewrites = !rules.has.equations.is_empty();
        rules.rewrites
    }

    /// The search once more, if a fit by η was held back. Where it fails, all stands as the first search has left it.
    pub fn rewrites_by_eta_too(&mut self, goal: Val, may: Means, steps: u64) -> Res<Option<Proof>> {
        if !self.rules.by_eta.wanted {
            return Ok(None);
        }
        let it = &self.rules.search.rewriting;
        let was = (it.wanted.clone(), it.left, it.looped.len());
        let barred = self.rules.barred.clone();
        self.rules.by_eta.held_back = false;
        self.tc.counts_anew();
        // (what did not fit once a count had run out may fit now)
        self.rules.search.table = Default::default();
        self.gives(Some(steps));
        let proof = self.searches(goal, self.depth, may)?.ok();
        if proof.is_none() {
            let it = &mut self.rules.search.rewriting;
            (it.wanted, it.left) = (was.0, was.1);
            it.looped.truncate(was.2);
            (self.rules.barred, self.rules.by_eta.held_back) = (barred, true);
        }
        Ok(proof)
    }

    /// The searches that rewrite have ended. Whether a rewriting was stopped, so that not every way was tried.
    pub fn a_rewriting_was_stopped(&mut self) -> bool {
        let it = &mut self.rules.search.rewriting;
        it.ended = true;
        it.cut || !it.stopped.is_empty()
    }

    /// Whether the equations have changed the call's goal.
    pub fn rewrote_the_goal(&self) -> bool {
        self.rules.search.rewriting.left.is_some()
    }

    /// The pass, for a refusal.
    pub fn rewriting_pass(&self, ended: Ended, share: u64) -> Part {
        let (rules, cx) = (&self.rules, self.tc.cx);
        let cut = rules.search.rewriting.cut;
        let ended = if cut { Ended::BrokeOff } else { ended };
        let (it, mut entries) = (&rules.search.rewriting, Vec::new());
        for (n, equation) in rules.has.equations.iter().enumerate() {
            if entries
                .iter()
                .all(|it: &(usize, _)| it.0 != equation.of.entry)
            {
                entries.push((equation.of.entry, n));
            }
        }
        let wanted = |&(equation, of, premise): &(usize, Option<Tm>, Tm)| {
            let of = of.map_or(Part::Absent, |t| Part::Tm(cx, t));
            Part::Row(vec![
                ("equation", rules.entry(equation)),
                ("fits_a_part_of", of),
                ("premise", Part::Tm(cx, premise)),
            ])
        };
        let more = |all: usize, named| Part::Number(all.saturating_sub(named) as i128);
        let named = entries.iter().take(NAMED.0).map(|it| rules.entry(it.1));
        let stopped = it.stopped.iter().map(|it| it.1.clone());
        let left = it.left.map_or(Part::Absent, |it| Part::Val(cx, it));
        // (with more fits they may have proofs)
        let all = if it.ran_out { &[] } else { &it.wanted[..] };
        let told = all.iter().take(NAMED.1).map(wanted);
        Part::Form(
            "Rewriting",
            vec![
                ("ended", ended.part(share)),
                ("equations", Part::List(named.collect())),
                ("more_equations", more(entries.len(), NAMED.0)),
                ("stopped", Part::List(stopped.collect())),
                ("wanted", Part::List(told.collect())),
                ("more_wanted", more(all.len(), NAMED.1)),
                ("rewritten_to", left),
            ],
        )
    }

    /// The proof under an idle `let` for each term with `let`s that has served a rewriting search as an equation or a lemma.
    /// The rounds write such a term without them, and the declaration rests on what they name.
    pub fn with_the_lets(&mut self, mut proof: Tm) -> Tm {
        let (cx, state, mut bound) = (self.tc.cx, &self.rules.search, Vec::new());
        for it in (self.list.kept.iter()).filter(|_| state.rewriting.proved) {
            let a_lemma = |f: &Fact| f.of.entry == it.entry;
            let served = state.served.entries.contains(&it.entry)
                && (state.rewriting.applied.contains(&it.entry)
                    || it.levels.is_empty() && self.list.facts.iter().any(a_lemma));
            let a_let = |node: Node| matches!(node, Node::Let(..));
            if let Lemma::Term(term) = it.lemma
                && served
                && !bound.contains(&it.entry)
                && any_node(self.tc.m.terms, term, &mut Default::default(), a_let)
            {
                bound.push(it.entry);
                let (term, ty) = self.tc.at_level_0(cx, (term, it.ty), &it.levels);
                let (ty, body) = (self.tc.m.quote(cx, ty), self.tc.m.shift(proof, 1));
                proof = self.tc.m.out().let_in(Name(0), ty, term, body);
            }
        }
        proof
    }

    /// The notes on entries that rewrite nothing, and on stops where a proof was found.
    pub fn notes_of_rewriting(&mut self, refused: bool) {
        let (it, at, listed) = (&self.rules.search.rewriting, self.tc.at, &self.list.listed);
        let told = |it: &&(usize, Part, bool)| listed[it.0].by.is_none() && (it.2 || refused);
        let unfit = it.unfit.iter().filter(told).map(|it| (it.0, it.1.clone()));
        let looped = (it.looped.iter()).map(|&k| (k, Part::Form("FitsItsOwnResult", Vec::new())));
        let (mut once, mut rows) = (Vec::new(), Vec::new());
        for (entry, why) in unfit.chain(looped) {
            if !once.contains(&entry) {
                once.push(entry);
                let row = vec![("entry", listed[entry].written()), ("why", why)];
                rows.push(Part::Row(row));
            }
        }
        if !rows.is_empty() {
            let entries = vec![("entries", Part::List(rows))];
            self.tc.note(at, "search-does-not-rewrite-by", entries);
        }
        for stop in it.stopped.iter().filter(|_| !refused && it.proved) {
            let stop = vec![("stop", stop.1.clone())];
            self.tc.note(at, "search-a-rewriting-was-stopped", stop);
        }
    }
}
