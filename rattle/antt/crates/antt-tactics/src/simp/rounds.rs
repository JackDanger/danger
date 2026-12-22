// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rounds, passes of three rounds, and the wider means that follow when a pass rewrites nothing.

pub use super::loops::Endless;

use super::apply::{Applies, Instance, Place};
use super::loops::Watch;
use super::places::{Again, Over};
use super::{Told, add_new, once};
use crate::matcher::Costly;
use crate::no::{Part, Res};
use crate::rules::{Marks, Round, Rules};
use crate::tc::Tc;
use crate::walk::{IN_THE_CASES, Way};
use antt_values::{Cx, Level, Machine, Node, Sort, Tm, Val};

/// The reading and wishes of the rewriting in progress. A side condition sets the outer one aside and begins with a new one.
#[derive(Default)]
pub struct Rounds {
    /// the context of the type that the round rewrites, with the round's dimension if it goes by paths
    pub root: Option<Cx>,
    /// The reading under binders is on; it was wanted while it was off. The search for a side condition goes by these too.
    pub second: bool,
    pub left_open: bool,
    /// the equation whose arguments are being filled
    pub trying: Option<usize>,
    /// how many rounds are paused around these
    pub(super) depth: u32,
    /// the wider means that are on, and those that were wanted
    pub(super) on: Means,
    pub(super) wanted: Means,
    /// something has fitted by η since the last rewrite
    pub(super) met_eta: bool,
    /// the equations that [`Rounds::may_differ`] has named since the last rewrite, and whether it has named all
    differ: (Vec<usize>, bool),
    /// only those are tried, since the others have just been tried at the same places
    only_those: bool,
    /// the equations that fit by η only before the first rewrite, and whether at one place alone
    eta_first: (Vec<usize>, bool),
    /// by the call's own rounds
    rewritten: bool,
    /// whether function parts are wanted is of interest also after a rewrite
    parts_matter: bool,
}

/// The means after the reading under binders, in their order. Cases, calls as they compute and calls as written are the *late stages*.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub(super) struct Means {
    /// functions that are applied further are places
    pub parts: bool,
    /// the cases of stuck eliminators are entered
    pub cases: bool,
    /// an applied variable of a lemma fits
    pub applied: bool,
    /// calls are read as they compute
    pub computed: bool,
    /// calls are read as they are written
    pub held: bool,
}

impl Means {
    fn or(self, other: Means) -> Means {
        Means {
            parts: self.parts || other.parts,
            cases: self.cases || other.cases,
            applied: self.applied || other.applied,
            computed: self.computed || other.computed,
            held: self.held || other.held,
        }
    }
}

impl Rounds {
    /// The reading under binders is to try this equation again; `None`: all of them.
    pub fn may_differ(&mut self, equation: Option<usize>) {
        add_new(&mut self.differ.0, equation);
        self.differ.1 |= equation.is_none();
    }

    pub(super) fn tries(&self, n: usize) -> bool {
        !self.only_those || self.differ.1 || self.differ.0.contains(&n)
    }

    /// It is to be found out whether function parts are wanted.
    pub(super) fn asks_for_parts(&self) -> bool {
        !self.wanted.parts && (self.parts_matter || !self.rewritten)
    }

    /// `first`: the round has rewritten no other place yet.
    pub(super) fn holds_eta_back(&self, n: usize, first: bool) -> bool {
        (self.rewritten || self.eta_first.1 && !first) && self.eta_first.0.contains(&n)
    }

    /// After a round that has rewritten something, the plain places come first again.
    fn anew(&mut self) {
        (self.second, self.left_open, self.only_those) = (false, false, false);
        (self.on.parts, self.met_eta) = (false, false);
        self.rewritten |= self.depth == 0;
        self.differ = Default::default();
    }
}

/// One instance that a round has put, with where it stands.
pub struct Fired {
    pub equation: usize,
    pub at: Place,
    pub way: Way,
    /// of an ↔ step: the place around it, by its number among the ways of the round; past their end if there is none
    pub around: usize,
    pub by: Instance,
    /// Of a step by a path: the term that stands at the place in the line, and what replaces it in the goal that is left.
    pub put: Tm,
    pub end: Tm,
}

/// A round that stands: what carries a term across it, and the type that it leaves.
#[derive(Clone)]
pub struct Turn {
    by: Evidence,
    left: Val,
}

#[derive(Clone, Copy)]
enum Evidence {
    /// A line of types under its dimension. What stood is at 0, or, `back`, at 1.
    Line {
        line: Tm,
        back: bool,
    },
    Map(Tm),
}

/// A round that is ill typed.
#[derive(Clone)]
pub struct Refused {
    /// the equations of the round, each once
    pub by: Vec<usize>,
    /// it is one of ↔ steps
    pub a_function: bool,
    /// a `Part::Kernel`, for the fields `refusal` and `line`
    pub kernel: Part,
}

/// Why rounds ended before they came to rest.
pub enum Short {
    Refused(Refused),
    Endless(Endless),
    /// `Rules::most_rounds` are made, and another would rewrite
    Rounds,
}

/// At rest: the rounds that stand, in their order, and what the last one leaves.
pub type Came = Result<(Vec<Turn>, Val), Short>;

/// What an attempt of the call asks of its rounds.
#[derive(Default)]
pub(super) struct Plan {
    /// `at h`: the evidence leads from what stood to what is left
    pub forward: bool,
    /// a bare `simp L`, which serves only if the constant path closes what is left
    pub closes: bool,
    /// function parts follow the reading under binders
    pub parts: bool,
    /// the late stages may follow, with or without that of the cases
    pub late: bool,
    pub skips_cases: bool,
    /// as `walk::How` has it
    pub not_inside: Option<u64>,
    /// the count of steps past which rounds that are a try give up
    pub a_try_until: u64,
    /// calls are read as they are written from the start
    pub held: bool,
    /// these fit by η only before the first rewrite, and at the first place of such a round
    pub alone: Vec<usize>,
    /// what `tc.doing` calls the type
    pub whole: &'static str,
}

impl Plan {
    /// A look-up has been left out for `not_inside`. Then no late stage begins.
    fn is_a_try(&self, tc: &Tc) -> bool {
        self.not_inside.is_some() && tc.matcher.lacked > 0
    }
}

/// What the call learns of its rounds besides what they came to.
#[derive(Default)]
pub(super) struct Seen {
    /// the means that were wanted at the last rest; function parts, at any rest
    pub wanted: Means,
    /// the late stage that was stopped and undone
    pub stopped: Means,
    /// the equations for whose fits by η the rounds were begun again
    pub begun_again_for_eta: Vec<usize>,
    /// the calls as written gave a rewrite
    pub kept_the_calls: bool,
    /// under `Plan::closes`, if something was rewritten: the constant path for what is left
    pub closed: Option<Tm>,
}

/// The steps that a round costs besides its work, so that a share of steps bounds the number of rounds.
const A_TURN: u64 = 80;
/// How often the stage of computed calls begins anew. What it has computed is kept, so it may get further each time.
const AGAIN: u32 = 3;

/// The means that may follow at rest.
struct May {
    second: bool,
    iff: bool,
    wider: Means,
}

/// One rewriting under way.
#[derive(Clone)]
struct Run {
    turns: Vec<Turn>,
    goal: Val,
    watch: Watch,
    /// the last round's line, if it went by paths
    written: Option<(Over, Tm)>,
    /// for each kind of round, the reading in which it has found nothing in `goal`, and what it wanted
    rested: [Option<((bool, bool, Means), Means)>; 3],
    /// a round was refused at all its places
    refused: bool,
    /// the equations that were applied by η and are not held back; whether the steps for η have been granted a second time
    by_eta: (Vec<usize>, bool),
    /// the constant path for `goal`, if that was asked
    closed: Option<Option<Tm>>,
}

/// All that is put back if what follows is undone. The note on what is open, which is made once a call, stays.
struct Stood {
    run: Run,
    marks: Marks,
    told: Told,
    cut: Vec<(bool, Option<usize>)>,
    on: Means,
    wanted: Means,
}

/// The late stages of a rewriting.
#[derive(Default)]
struct Late {
    /// `give_up_at` outside them
    outer: u64,
    /// what stood before the first
    before: Option<Stood>,
    /// the one in progress, and how many turns stood when it began
    stage: Means,
    begun: Option<usize>,
    /// how often the stage of computed calls has begun
    computed: u32,
}

impl Late {
    fn within(outer: u64) -> Late {
        Late {
            outer,
            ..Late::default()
        }
    }
}

/// What a round or a pass came to.
enum Went {
    Rest,
    On,
    Short(Short),
    /// the rounds are to begin again, with these held back
    ByEta(Vec<usize>),
}

/// What a round rewrites, before it stands.
struct Made {
    by: Evidence,
    left: Val,
    fired: Vec<Fired>,
    ways: Vec<(Way, usize)>,
    written: Option<(Over, Tm)>,
}

impl Run {
    fn over(goal: Val) -> Run {
        Run {
            turns: Vec::new(),
            goal,
            watch: Watch::default(),
            written: None,
            rested: [None; 3],
            refused: false,
            by_eta: Default::default(),
            closed: None,
        }
    }

    fn closes(&mut self, tc: &mut Tc, cx: Cx) -> bool {
        let goal = self.goal;
        (self.closed.get_or_insert_with(|| tc.refl(cx, goal))).is_some()
    }
}

impl Rules {
    /// The call's own rounds over the type `ty` of `cx`.
    pub(super) fn rounds(&mut self, tc: &mut Tc, it: (Cx, Val), plan: &Plan) -> Res<(Came, Seen)> {
        let may = May {
            second: true,
            iff: true,
            wider: Means {
                parts: plan.parts,
                cases: plan.late && !plan.skips_cases,
                applied: false,
                computed: plan.late,
                held: plan.late,
            },
        };
        (self.kept.places, self.kept.overrun) = Default::default();
        self.rounds = Rounds {
            eta_first: (plan.alone.clone(), !plan.alone.is_empty()),
            parts_matter: plan.closes || plan.parts || tc.seeks_advice(),
            ..Rounds::default()
        };
        (self.rounds.on.held, self.rounds.second) = (plan.held, plan.held);
        self.run(tc, it, plan, &may)
    }

    /// Rounds by paths over `ty`, for a side condition or for `search`. The rounds around them learn which means were wanted.
    pub fn rounds_of_their_own(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Res<Came> {
        tc.m.meter.probe();
        let outer = std::mem::take(&mut self.rounds);
        let may = May {
            second: match self.rewrites {
                true => self.late.as_ref().is_none_or(|it| it.on),
                false => outer.second,
            },
            iff: false,
            wider: Means {
                parts: !self.rewrites && outer.on.parts,
                computed: !self.rewrites && outer.on.computed,
                held: self.rewrites,
                ..Means::default()
            },
        };
        let plan = Plan {
            closes: !self.rewrites,
            whole: "the goal",
            ..Plan::default()
        };
        self.rounds.depth = outer.depth + 1;
        (self.rounds.eta_first, self.rounds.rewritten) = (outer.eta_first.clone(), outer.rewritten);
        self.rounds.parts_matter = outer.parts_matter || !outer.rewritten;
        let (doing, give_up_at) = (tc.doing.clone(), self.give_up_at);
        let came = self.run(tc, (cx, ty), &plan, &may);
        (tc.doing, self.give_up_at) = (doing, give_up_at);
        let inner = std::mem::replace(&mut self.rounds, outer);
        if inner.left_open && !may.second {
            if self.rewrites {
                self.reads_late();
            }
            self.rounds.left_open = true;
            self.rounds.may_differ(self.rounds.trying);
        }
        self.rounds.wanted.parts |= inner.wanted.parts;
        self.rounds.wanted.computed |= inner.wanted.computed;
        Ok(came?.0)
    }

    fn stood(&self, run: &Run) -> Stood {
        Stood {
            run: run.clone(),
            marks: self.marks(),
            told: self.told.clone(),
            cut: self.cut.clone(),
            on: self.rounds.on,
            wanted: self.rounds.wanted,
        }
    }

    fn back_to(&mut self, it: Stood) -> Run {
        self.put_marks(it.marks);
        (self.told, self.cut) = (it.told, it.cut);
        self.rounds.anew();
        (self.rounds.on, self.rounds.wanted) = (it.on, it.wanted);
        self.rounds.rewritten &= self.rounds.depth > 0 || !it.run.turns.is_empty();
        it.run
    }

    /// Passes, until one rewrites nothing and no further means is due.
    fn run(
        &mut self,
        tc: &mut Tc,
        (cx, ty): (Cx, Val),
        plan: &Plan,
        may: &May,
    ) -> Res<(Came, Seen)> {
        let (mut run, mut seen) = (Run::over(ty), Seen::default());
        let (top, outer) = (self.rounds.depth == 0, self.give_up_at);
        seen.begun_again_for_eta.clone_from(&plan.alone);
        if top {
            self.tells_what_it_does(tc, plan.whole, 0, &[]);
        }
        let mut start = top.then(|| self.stood(&run));
        let mut late = Late::within(outer);
        let mut short = loop {
            self.limits_a_try(tc, plan);
            if tc.steps() > self.give_up_at {
                self.gives_up();
                break None;
            }
            match self.pass(tc, cx, &mut run, plan, may)? {
                Went::Short(it) => break Some(it),
                Went::ByEta(held) => {
                    let it = start.take().expect("the call's own rounds");
                    run = self.back_to(it);
                    self.rounds.second = plan.held;
                    self.rounds.eta_first.0.extend(&held);
                    seen.begun_again_for_eta.extend(held);
                    (start, late) = (Some(self.stood(&run)), Late::within(outer));
                    (self.give_up_at, self.gave_up, self.kept.overrun) = (outer, false, false);
                }
                _ if self.is_stopped() => break None,
                Went::On => {}
                Went::Rest => {
                    if !self.goes_on(tc, (cx, &mut run, &mut late), (plan, may), &mut seen) {
                        break None;
                    }
                }
            }
        };
        self.give_up_at = outer;
        let badly = short.is_some() || self.gave_up || self.kept.overrun;
        (tc.matcher.cut_short).update(|was| was || badly || self.is_stopped());
        if let Some(before) = late.before.filter(|_| badly) {
            run = self.before_the_late_stages(tc, before);
            (short, seen.stopped) = (None, late.stage);
        }
        seen.wanted = Means {
            parts: seen.wanted.parts,
            ..self.rounds.wanted
        };
        seen.kept_the_calls = top && self.rounds.on.held && !run.turns.is_empty();
        if top && plan.closes && short.is_none() && !(self.gave_up || run.turns.is_empty()) {
            // (of a try the call asks this itself, within a bound)
            if !plan.is_a_try(tc) {
                run.closes(tc, cx);
            }
            seen.closed = run.closed.flatten();
        }
        Ok((short.map_or(Ok((run.turns, run.goal)), Err), seen))
    }

    /// The share of a try holds from the first look-up that is left out.
    fn limits_a_try(&mut self, tc: &Tc, plan: &Plan) {
        if plan.is_a_try(tc) {
            self.give_up_at = self.give_up_at.min(plan.a_try_until);
        }
    }

    /// Undoes late stages that have not ended well. The searches that they cut short are still told.
    fn before_the_late_stages(&mut self, tc: &mut Tc, before: Stood) -> Run {
        let (computed, cut) = (self.rounds.wanted.computed, std::mem::take(&mut self.cut));
        let run = self.back_to(before);
        let wanted = &mut self.rounds.wanted.computed;
        *wanted = self.rounds.depth == 0 && (*wanted || computed);
        (self.cut, self.kept.overrun) = (cut, false);
        if self.gave_up && tc.steps() <= self.give_up_at {
            (self.gave_up, self.spent) = (false, false);
        }
        run
    }

    /// At rest: turns on the next means, if one is due.
    fn goes_on(
        &mut self,
        tc: &mut Tc,
        (cx, run, late): (Cx, &mut Run, &mut Late),
        (plan, may): (&Plan, &May),
        seen: &mut Seen,
    ) -> bool {
        let (top, now) = (self.rounds.depth == 0, &mut self.rounds);
        if top && !run.by_eta.0.is_empty() && !run.by_eta.1 && !tc.is_still_paid(Costly::ByEta) {
            // (the rest may be owed to the steps for η, which have run out: they are granted once more)
            tc.counts_anew();
            (run.by_eta.1, run.rested) = (true, [None; 3]);
            self.kept.places = Default::default();
            return true;
        }
        let parts = may.wider.parts && now.wanted.parts && !now.on.parts;
        let rewritten = !run.turns.is_empty();
        if (now.met_eta || parts) && plan.closes && rewritten && run.closes(tc, cx) {
            return false;
        }
        if !now.second && now.left_open && may.second {
            (now.second, now.only_those) = (true, true);
            return true;
        }
        seen.wanted.parts |= now.wanted.parts;
        if parts {
            (now.on.parts, now.second, now.only_those) = (true, true, false);
            return true;
        }
        if now.wanted.applied && !now.on.applied && late.begun == Some(run.turns.len()) {
            (now.on.applied, now.second, now.only_those) = (true, may.second, false);
            return true;
        }
        let a_try = plan.is_a_try(tc);
        let again = late.computed <= AGAIN;
        let Some(next) = self.next_stage(tc, run, (may, again)).filter(|_| !a_try) else {
            return false;
        };
        // A late stage comes only where the call would be refused, and on a share of steps.
        if top && rewritten && (!plan.closes || run.closes(tc, cx)) {
            return false;
        }
        if late.before.is_none() {
            late.before = Some(self.stood(run));
        }
        if tc.steps() <= late.outer {
            self.kept.overrun |= std::mem::take(&mut self.gave_up);
        }
        self.give_up_at = (late.outer).min(tc.steps().saturating_add(IN_THE_CASES));
        (late.stage, late.begun, run.rested) = (next, Some(run.turns.len()), [None; 3]);
        late.computed += u32::from(next.computed);
        let now = &mut self.rounds;
        (now.on.cases, now.on.computed, now.on.held) = (!next.held, next.computed, next.held);
        (now.second, now.only_those) = (may.second, false);
        true
    }

    /// The first of the late stages that is wanted and may come.
    /// `again`: the stage of computed calls may begin once more.
    fn next_stage(&mut self, tc: &mut Tc, run: &Run, (may, again): (&May, bool)) -> Option<Means> {
        let (on, wanted, may) = (self.rounds.on, self.rounds.wanted, may.wider);
        let mut next = Means::default();
        let past = self.gave_up || tc.steps() > self.give_up_at;
        if may.cases && (wanted.cases || wanted.applied) && !(on.cases || on.held) {
            next.cases = true;
        } else if may.computed && wanted.computed && !on.held && (!on.computed || past) {
            // (anew, if a condition's rounds were cut short of it)
            next.computed = again;
        } else if may.held && !on.held && run.refused && run.turns.is_empty() {
            next.held = !self.rewrites || tc.matcher.last_try.asked();
        }
        Some(next).filter(|it| *it != Means::default())
    }

    /// A round of each kind, each over what the one before has left.
    fn pass(&mut self, tc: &mut Tc, cx: Cx, run: &mut Run, plan: &Plan, may: &May) -> Res<Went> {
        let (mut went, now) = (Went::Rest, &mut self.rounds);
        let mut wanted = Means {
            parts: (run.rested.iter().flatten()).any(|it| it.1.parts),
            applied: now.wanted.applied && now.only_those,
            ..Means::default()
        };
        for round in [Round::Unmarked, Round::Marked, Round::Iff] {
            let k = round as usize;
            let now = (self.rounds.second, self.rounds.only_those, self.rounds.on);
            let idle = round == Round::Iff && !may.iff || !self.has.equations.has(round);
            if idle || self.is_stopped() {
                continue;
            }
            if let Some((_, had)) = run.rested[k].filter(|it| it.0 == now) {
                wanted = wanted.or(had);
                continue;
            }
            self.rounds.wanted = Means {
                parts: wanted.parts && matches!(went, Went::Rest),
                ..Means::default()
            };
            let made = match round {
                Round::Iff => self.by_functions(tc, cx, run, plan)?,
                _ => self.by_paths(tc, cx, run, plan, round)?,
            };
            match made.map_or_else(|it| it, |it| self.stands(tc, (cx, round), run, plan, it)) {
                Went::Rest => run.rested[k] = Some((now, self.rounds.wanted)),
                Went::On => went = Went::On,
                other => {
                    self.rounds.wanted = wanted.or(self.rounds.wanted);
                    return Ok(other);
                }
            }
            wanted = wanted.or(self.rounds.wanted);
        }
        self.rounds.wanted = wanted;
        Ok(went)
    }

    fn by_functions(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        run: &Run,
        plan: &Plan,
    ) -> Res<Result<Made, Went>> {
        self.rounds.root = Some(cx);
        // (a variable that the last line names counts as named, also if what is left does not name it)
        let goal = (run.written).map_or(run.goal, |(over, line)| over.at_its_end(tc, line));
        Ok(
            match crate::iff::round(tc, self, (cx, goal), plan.forward)? {
                None => Err(Went::Rest),
                Some(Err(no)) => Err(Went::Short(Short::Refused(no))),
                Some(Ok(it)) => Ok(Made {
                    by: Evidence::Map(it.map),
                    left: it.left,
                    fired: it.fired,
                    ways: it.ways,
                    written: None,
                }),
            },
        )
    }

    fn by_paths(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        run: &mut Run,
        plan: &Plan,
        round: Round,
    ) -> Res<Result<Made, Went>> {
        let over = Over {
            line: tc.m.assume(cx, Val::INTERVAL).0,
            goal: run.goal,
            round,
            not_inside: plan.not_inside,
            began: tc.steps(),
        };
        self.rounds.root = Some(over.line);
        let fits = self.left.1;
        self.limits_a_try(tc, plan);
        let Some(first) = self.walk(tc, over, &Again::default())? else {
            return Ok(Err(Went::Rest));
        };
        self.limits_a_try(tc, plan);
        Ok(match self.typed(tc, over, first, fits)? {
            Ok(_) if self.is_stopped() => Err(Went::Rest),
            Ok(walked) => {
                let (line, back) = (walked.body, round == Round::Marked);
                Ok(Made {
                    by: Evidence::Line { line, back },
                    left: walked.left(tc, over),
                    fired: walked.fired,
                    ways: Vec::new(),
                    written: Some((over, line)),
                })
            }
            Err((no, true)) => Err(Went::Short(Short::Refused(no))),
            Err((no, false)) => {
                run.refused = true;
                if self.rounds.depth == 0 {
                    self.told.refused.get_or_insert(no);
                }
                Err(Went::Rest)
            }
        })
    }

    /// Keeps the round, marks what has served in it, and looks whether the rounds go on for ever.
    fn stands(
        &mut self,
        tc: &mut Tc,
        (cx, round): (Cx, Round),
        run: &mut Run,
        plan: &Plan,
        made: Made,
    ) -> Went {
        if run.turns.len() >= self.most_rounds {
            return Went::Short(Short::Rounds);
        }
        let (was, top) = (run.goal, self.rounds.depth == 0);
        if top && self.rounds.on.held && run.turns.is_empty() {
            self.told.left_alone.clear();
        }
        let (by, left, fired) = (made.by, made.left, &made.fired);
        for it in fired {
            let [applied, filled] = &it.by.served;
            (applied.iter().chain([&it.equation])).for_each(|&n| self.applied[n] = true);
            // (a search may have used givens of its own, which it has taken off again)
            let lent = (filled.iter().chain(&it.by.used)).filter_map(|&n| self.has.givens.get(n));
            lent.for_each(|it| it.filled.set(true));
        }
        let free = |it: &&Fired| it.by.by_eta && !self.rounds.eta_first.0.contains(&it.equation);
        let by_eta = once(fired.iter().filter(free).map(|it| it.equation));
        let (Evidence::Line { line: evidence, .. } | Evidence::Map(evidence)) = by;
        tc.spend(A_TURN);
        run.turns.push(Turn { by, left });
        (run.goal, run.written, run.rested, run.closed) = (left, made.written, [None; 3], None);
        let last = once(fired.iter().map(|it| it.equation));
        self.tells_what_it_does(tc, plan.whole, run.turns.len(), &last);
        let endless = (run.watch).after(tc, self, (cx, round), evidence, (fired, made.ways));
        self.rounds.anew();
        add_new(&mut run.by_eta.0, by_eta.iter().copied());
        let due = endless.is_some() || run.by_eta.1 && !by_eta.is_empty();
        if !(top && due && !run.by_eta.0.is_empty()) {
            return endless.map_or(Went::On, |it| Went::Short(Short::Endless(it)));
        }
        // An equation that runs on by η is not refused but held back: from the start, or from here if what is left converts with what stood.
        let held = match endless.is_some() && !by_eta.is_empty() {
            true => by_eta.clone(),
            false => std::mem::take(&mut run.by_eta.0),
        };
        let same = |tc: &mut Tc| tc.m.conv_ty(cx.depth as usize, was, left);
        if by_eta.is_empty() || tc.a_look(IN_THE_CASES, same) != Some(true) {
            return Went::ByEta(held);
        }
        run.by_eta.0.retain(|n| !held.contains(n));
        self.rounds.eta_first.0.extend(held);
        run.watch = Watch::default();
        Went::On
    }

    /// For the words of a call that breaks off.
    fn tells_what_it_does(&self, tc: &mut Tc, whole: &'static str, rounds: usize, last: &[usize]) {
        let inner = self.rounds.depth > 0 && !self.rewrites;
        let whole = match &tc.doing {
            Part::Form("simp-rounds", it) if inner => it[0].1.clone(),
            _ => Part::Word(whole),
        };
        let written = |&n: &usize| self.listed_as(n).written();
        let fields = vec![
            ("whole", whole),
            ("in_a_condition", Part::Flag(inner)),
            ("rounds", Part::Number(rounds as i128)),
            ("last", Part::List(last.iter().map(written).collect())),
        ];
        tc.doing = Part::Form("simp-rounds", fields);
    }
}

pub trait Carries {
    /// Carries a term of what the rounds left back to the type of `cx` at which they began. The term comes with the number of variables
    /// that it has beyond `cx`, and so has the result. `level`: that of the first type, for `rw::coerced`.
    fn carried_back(&mut self, cx: Cx, turns: &[Turn], level: Option<Level>, _: (Tm, u32)) -> Tm;
    /// The other way, by rounds that were made `forward`.
    fn carried_on(&mut self, turns: &[Turn], term: Tm) -> Tm;
}

impl Carries for Tc<'_, '_> {
    fn carried_back(
        &mut self,
        cx: Cx,
        turns: &[Turn],
        mut level: Option<Level>,
        (mut term, more): (Tm, u32),
    ) -> Tm {
        let mut levels = Vec::new();
        for (k, it) in turns.iter().enumerate() {
            levels.push(level);
            if let (Evidence::Map(_), Some(_), true) = (it.by, level, k + 1 < turns.len()) {
                level = match self.m.sort_of(cx.depth, it.left) {
                    Sort::Kan(l) => Some(l),
                    _ => None,
                };
            }
        }
        for (it, level) in turns.iter().zip(levels).rev() {
            term = carried(self, it.by, (true, level), (term, more));
        }
        term
    }

    fn carried_on(&mut self, turns: &[Turn], term: Tm) -> Tm {
        (turns.iter()).fold(term, |term, it| {
            carried(self, it.by, (false, None), (term, 0))
        })
    }
}

/// Over one turn: from what is left to what stood, if `home`.
fn carried(
    tc: &mut Tc,
    by: Evidence,
    (home, level): (bool, Option<Level>),
    (term, more): (Tm, u32),
) -> Tm {
    match by {
        Evidence::Map(f) => {
            let f = tc.m.shift(f, more);
            crate::iff::applied(tc, f, term, !home)
        }
        Evidence::Line { line, back } => {
            let line = tc.m.shifted(line, more, 1);
            let [zero, one] = [Node::Zero, Node::One].map(|end| tc.mk(end));
            let [r, s] = match home == back {
                true => [zero, one],
                false => [one, zero],
            };
            crate::rw::coerced(tc, level, [r, s, line, term])
        }
    }
}

/// Whether `t` may name the variable of index `x`, by what the store knows of `t` at no cost. A no is sure.
pub fn may_name(m: &Machine, t: Tm, x: u32) -> bool {
    let listed = |far: &[u32]| far.binary_search(&x).is_ok();
    x < m.terms.loose(t)
        && (m.terms.rooted(t)
            || match x {
                ..63 => m.terms.mask(t) >> x & 1 == 1,
                _ => m.terms.far(t).is_none_or(listed),
            })
}
