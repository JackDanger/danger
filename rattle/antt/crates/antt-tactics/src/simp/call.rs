// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The call: its first rounds, the later attempts in their order, and the last tries.

use super::Kept;
use super::apply::Why;
use super::rounds::{Came, Plan, Seen, Short};
use super::told::names_of;
use crate::added::*;
use crate::fields;
use crate::lemma::Lemma;
use crate::matcher::{HeldBack, Last};
use crate::no::{Class, Part};
use crate::rules::{Equation, Equations, Gives, Listed, Lists, Marks, Role, Rules};
use crate::rw::kan_goal;
use crate::tc::{not_too_deep, up_to};
use crate::written::{How, Written};
use crate::{Given, Made, No, Res, Tc, walk};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::globals::Field;
use antt_values::limit::limit;
use antt_values::{DefId, Level, Limit, Set, Tm, Val, View};
use std::rc::Rc;

/// The steps of a short look, and of an attempt at another reading of the goal.
pub(super) const A_LOOK: u64 = 100_000;
const ANOTHER_READING: u64 = 1_000_000;

pub(super) struct Call {
    pub lists: Lists,
    opened: Rc<[DefId]>,
    pub listed: Rc<[Listed]>,
    pub roles: Vec<Role>,
    /// the term of `at h`
    pub subject: Option<Tm>,
    rest: Option<TmId>,
    /// what is rewritten, and its level if some equation is a path
    pub whole: Val,
    level: Option<Level>,
    kept: Kept,
    /// the steps of the first rounds
    first_steps: u64,
    /// by which of the two rules of `walk::settled` the goal has been written out
    settled: [bool; 2],
}

/// Rounds from the start, with what they leave to be told.
pub(super) struct Attempt {
    pub rules: Rules,
    pub came: Came,
    pub seen: Seen,
    /// as they were when it ended
    pub marks: Marks,
}

impl Attempt {
    fn is_at_rest(&self) -> bool {
        self.came.is_ok()
    }

    /// At rest, with nothing rewritten.
    fn is_idle(&self) -> bool {
        matches!(&self.came, Ok((turns, _)) if turns.is_empty())
    }

    fn left(&self) -> Option<Val> {
        self.came.as_ref().ok().map(|it| it.1)
    }
}

pub fn simp(tc: &mut Tc, given: Given) -> Res<Made> {
    let mut call = Call::read(tc, &given)?;
    let first = call.first_rounds(tc)?;
    let standing = call.later_attempts(tc, first);
    call.answer(tc, standing)
}

impl Call {
    fn read(tc: &mut Tc, given: &Given) -> Res<Call> {
        let items = Vec::from_iter(given.list.iter().flatten());
        let read = tc.entries(&items, given.list_at, false, None)?;
        let subject = given.subjects.first().map(|it| tc.opened(it));
        let whole = subject.as_ref().map_or(tc.goal, |it| it.ty);
        let whole = tc.determined(tc.cx, whole).map_err(|open| {
            let (kind, class) = (Kind::RewriteUndetermined, Class::NotDeterminedYet);
            let (rewrites, what) = names_of(subject.is_some());
            let shown = Part::Open(Part::Val(tc.cx, whole).into(), what);
            No::new(
                kind,
                class,
                "simp-what-it-rewrites-is-not-determined",
                tc.at,
            )
            .with("rewrites", Part::Word(rewrites))
            .with("refusal", shown)
            .about(open)
        })?;
        let by_paths = read.equations.iter().any(|it| it.gives == Gives::Path);
        let level = match by_paths {
            true => Some(kan_goal(tc, "simp", subject.is_some(), whole)?),
            false => None,
        };
        let mut equations = read.equations;
        if let Some(h) = given.subjects.first().map(|it| tc.function(it).term) {
            equations.retain(|it| it.gives != Gives::Proof || !is_itself(tc, it, h));
        }
        Ok(Call {
            lists: Lists {
                equations: Rc::new(Equations::new(tc, equations)),
                givens: read.givens,
                facts: read.facts.into(),
            },
            opened: read.opened.into(),
            listed: read.listed.into(),
            roles: read.roles,
            subject: subject.map(|it| it.term),
            rest: given.rests.first().copied(),
            whole,
            level,
            kept: Kept::default(),
            first_steps: 0,
            settled: [false; 2],
        })
    }

    /// It is a bare `simp L`.
    fn closes(&self) -> bool {
        self.subject.is_none() && self.rest.is_none()
    }

    /// Something was rewritten, and a bare call is closed.
    fn serves(&self, it: &Attempt) -> bool {
        it.is_at_rest() && !it.is_idle() && (!self.closes() || it.seen.closed.is_some())
    }

    pub fn plan(&self) -> Plan {
        Plan {
            forward: self.subject.is_some(),
            closes: self.closes(),
            late: true,
            whole: names_of(self.subject.is_some()).1,
            ..Plan::default()
        }
    }

    /// `fired`: calls are also taken at what their clauses have computed to.
    pub fn attempt(&mut self, tc: &mut Tc, from: Val, plan: &Plan, fired: bool) -> Res<Attempt> {
        let (lists, listed) = (self.lists.clone(), self.listed.clone());
        let mut rules = Rules::of(lists, self.opened.clone(), listed);
        (rules.has.givens.iter()).for_each(|it| it.filled.set(false));
        rules.kept = std::mem::take(&mut self.kept);
        rules.kept.forget_the_equations();
        rules.at_what_fired = Rc::new(HeldBack::new(fired));
        let (came, seen) = rules.rounds(tc, (tc.cx, from), plan)?;
        self.kept = std::mem::take(&mut rules.kept);
        let marks = rules.marks();
        Ok(Attempt {
            rules,
            came,
            seen,
            marks,
        })
    }

    /// An attempt on steps of its own. `None`: it broke off.
    fn later(&mut self, tc: &mut Tc, steps: u64, plan: &Plan, fired: bool) -> Option<Res<Attempt>> {
        tc.counts_anew();
        tc.a_later_step(steps, |tc| self.attempt(tc, self.whole, plan, fired))
    }

    /// It takes the place of `standing` if it serves.
    fn instead(&self, standing: &mut Attempt, made: Option<Res<Attempt>>) {
        if let Some(Ok(it)) = made
            && self.serves(&it)
        {
            *standing = it;
        }
    }

    /// Those of a bare call may at first leave out look-ups inside `⦃ ⦄`, and begin anew if that does not close the goal.
    fn first_rounds(&mut self, tc: &mut Tc) -> Res<Attempt> {
        let (whole, mut began, room) = (self.whole, tc.steps(), tc.room());
        let mut plan = self.plan();
        if !self.closes() {
            let made = self.attempt(tc, whole, &plan, false);
            self.first_steps = tc.steps() - began;
            return made;
        }
        let read = tc.read_by_others() || tc.stands.unfoldable || tc.stands.in_a_type;
        let brackets = |it: &Equation| !it.in_brackets.is_empty();
        if self.lists.equations.iter().any(brackets)
            && !(read || tc.may_wait() || tc.has_less_room())
        {
            (plan.not_inside, plan.a_try_until) = (Some(began + A_LOOK), began + room / 5 * 2);
        }
        let (marks, notes) = (tc.marks(), tc.notes.len());
        let made = match plan.not_inside {
            Some(_) => not_too_deep(tc, |tc| tc, |tc| self.below_the_ceiling(tc, &plan)),
            None => Some(self.below_the_ceiling(tc, &plan)),
        };
        let lacked = std::mem::take(&mut tc.matcher.lacked) > 0;
        let mut made = match made {
            Some(made) if !lacked => made.transpose()?,
            Some(Some(Ok(it))) => self.closed_soon(tc, it),
            None if !lacked => limit(Limit::Nesting),
            _ => None,
        };
        let mut in_vain = 0;
        if lacked && made.is_none() {
            in_vain = tc.steps() - began;
            tc.notes.truncate(notes);
            tc.gives_back(in_vain);
            tc.counts_anew();
            tc.m.price_terms_anew();
            tc.put_back(marks);
            (plan.not_inside, tc.refused_a_line, began) = (None, false, tc.steps());
            made = self.below_the_ceiling(tc, &plan).transpose()?;
        }
        self.first_steps = in_vain + tc.steps() - began;
        if let Some(made) = made.or_else(|| self.past_the_ceiling(tc, plan, room)) {
            return Ok(made);
        }
        loop {
            // (the ceiling breaks this off, and refuses the call by what it was doing)
            tc.spend(tc.room() + 1);
        }
    }

    /// After a refused line, rounds over the calls as they are written, on a hundredth of the call's `room` more.
    fn past_the_ceiling(&mut self, tc: &mut Tc, mut plan: Plan, room: u64) -> Option<Attempt> {
        (tc.refused_a_line && tc.may_try_again()).then_some(())?;
        let share = tc.allows_more(room / 100 * 2) / 2;
        (plan.held, plan.late, plan.not_inside) = (true, false, None);
        let as_written = |tc: &mut Tc| {
            let made = (!self.holds_data(tc)).then(|| self.attempt(tc, self.whole, &plan, false));
            made?.ok()
        };
        let made = tc.within(share, as_written).flatten();
        made.filter(|it| self.serves(it))
    }

    /// `None`: the rounds have met the call's ceiling.
    fn below_the_ceiling(&mut self, tc: &mut Tc, plan: &Plan) -> Option<Res<Attempt>> {
        let (steps, whole) = (tc.room().saturating_sub(1), self.whole);
        let work = |tc: &mut Tc| self.attempt(tc, whole, plan, false);
        up_to(tc, &|tc| tc, (steps, false), work)
    }

    /// Rounds that have left a place out stand only if what they leave, at rest or at the end of their share, is soon seen to be closed.
    fn closed_soon(&self, tc: &mut Tc, mut it: Attempt) -> Option<Attempt> {
        let left = it.left().filter(|_| !it.is_idle())?;
        let closed = |tc: &mut Tc| tc.a_look(A_LOOK, |tc| tc.refl(tc.cx, left)).flatten();
        it.seen.closed = Some(it.seen.closed.or_else(|| closed(tc))?);
        Some(it)
    }

    /// Whether what is rewritten may hold data; yes, if a look does not tell.
    fn holds_data(&self, tc: &mut Tc) -> bool {
        let look = |tc: &mut Tc| antt_refiner::may_hold_data(tc.m, tc.cx, self.whole);
        tc.a_look(A_LOOK, look).unwrap_or(true)
    }

    /// In the order of s4 §4.13, each only if what stands does not serve.
    fn later_attempts(&mut self, tc: &mut Tc, first: Attempt) -> Attempt {
        let mut standing = first;
        if !self.serves(&standing) && standing.rules.at_what_fired.wanted.get() {
            let made = self.later(tc, ANOTHER_READING, &self.plan(), true);
            self.instead(&mut standing, made);
        }
        if self.serves(&standing) {
            return standing;
        }
        let before_the_parts = self.at_function_parts(tc, &mut standing);
        self.other_readings(tc, &mut standing);
        self.by_other_roads(tc, &mut standing);
        let Some(mut first) = before_the_parts.filter(|_| self.closes() && !self.serves(&standing))
        else {
            return standing;
        };
        let put_off = tc.puts_off_a_try() && !(standing.is_idle() && tc.refused_a_line);
        if put_off || self.last_try(tc, &standing).is_some() {
            return standing;
        }
        self.other_readings(tc, &mut first);
        let stays = !first.is_idle() || !standing.is_idle() && self.last_try(tc, &first).is_some();
        if stays { first } else { standing }
    }

    /// Gives the attempt that stood before, if this one takes its place.
    fn at_function_parts(&mut self, tc: &mut Tc, standing: &mut Attempt) -> Option<Attempt> {
        (standing.is_at_rest() && standing.seen.wanted.parts).then_some(())?;
        (!self.was_handed_what_is_open(tc)).then_some(())?;
        let plan = Plan {
            parts: true,
            ..self.plan()
        };
        let Some(made) = self.later(tc, 4 * self.first_steps + A_LOOK, &plan, false) else {
            tc.note(tc.at, "simp-function-parts-took-too-many-steps", Vec::new());
            return None;
        };
        let made = made.ok()?;
        if let Err(Short::Endless(how)) = &made.came {
            let how = vec![("how", how.part(&made.rules))];
            tc.note(tc.at, "simp-function-parts-seemed-not-to-end", how);
        }
        let unserved =
            made.is_at_rest() && standing.is_idle() && nothing_is_open(tc) && !tc.is_brief();
        (self.serves(&made) || unserved).then(|| std::mem::replace(standing, made))
    }

    /// The goal written out, an equation at one place alone, and the way past a stage that was stopped.
    fn other_readings(&mut self, tc: &mut Tc, standing: &mut Attempt) {
        if let Some(computed) = self.writes_out(tc, standing) {
            self.settled[usize::from(computed)] = true;
            let (whole, plan) = (self.whole, self.plan());
            tc.counts_anew();
            let made = tc.a_later_step(ANOTHER_READING, |tc| {
                let from = walk::settled(tc, tc.cx, whole, computed)?;
                Some(self.attempt(tc, from, &plan, false))
            });
            self.instead(standing, made.flatten());
        }
        if self.serves(standing) || !self.closes() {
            return;
        }
        if standing.is_at_rest() && !standing.seen.begun_again_for_eta.is_empty() {
            let plan = Plan {
                alone: standing.seen.begun_again_for_eta.clone(),
                ..self.plan()
            };
            let made = self.later(tc, A_LOOK, &plan, false);
            self.instead(standing, made);
        }
        let (stopped, steps) = (standing.seen.stopped, self.first_steps + A_LOOK);
        if self.serves(standing) || !(stopped.cases || stopped.computed) {
            return;
        }
        let mut plan = self.plan();
        if stopped.cases
            && standing.seen.wanted.computed
            && !self.holds_data(tc)
            && tc.has_the_last_word()
        {
            plan.skips_cases = true;
            let made = self.later(tc, steps, &plan, false);
            self.instead(standing, made);
        }
        if !self.serves(standing) && tc.refused_a_line && tc.may_try_again() && !self.holds_data(tc)
        {
            (plan.held, plan.late) = (true, false);
            let made = self.later(tc, steps, &plan, false);
            self.instead(standing, made);
        }
    }

    /// Whether the goal is to be written out, and by which rule of `walk::settled`.
    fn writes_out(&mut self, tc: &mut Tc, standing: &Attempt) -> Option<bool> {
        let passed_over = &standing.rules.told.not_applied;
        let wants = |it: &(usize, _)| matches!(it.1, Why::NotSupplied { .. });
        (standing.is_idle() && passed_over.iter().all(wants)).then_some(())?;
        let computed = !passed_over.is_empty() || standing.rules.told.put_off;
        (!self.settled[usize::from(computed)]).then_some(())?;
        let projects = |tc: &mut Tc, side| {
            let side = tc.fold(side);
            matches!(tc.m.view(side), View::Proj(..))
        };
        let may = |it: &&Equation| !matches!(it.heads.last, Last::Con(_) | Last::Lit);
        let mut sides = self.lists.equations.iter().filter(may);
        (computed || sides.any(|it| projects(tc, it.from))).then_some(())?;
        (!self.was_handed_what_is_open(tc)).then_some(computed)
    }

    /// Something is open in `h` or in the type of a given. An attempt that reads the goal more widely would then choose by what is not known yet.
    fn was_handed_what_is_open(&self, tc: &mut Tc) -> bool {
        !nothing_is_open(tc)
            && ((self.subject).is_some_and(|h| tc.m.first_in_term(h).is_some())
                || (self.lists.givens.iter()).any(|it| tc.is_open(tc.cx, it.ty)))
    }

    fn by_other_roads(&mut self, tc: &mut Tc, standing: &mut Attempt) {
        let (whole, closes) = (self.whole, self.closes());
        let may = |tc: &mut Tc| tc.may_try_again() && tc.may_answer_last(closes.then_some(whole));
        let due = !self.serves(standing) && tc.matcher.other_roads.wanted.get() && may(tc);
        if !due || self.was_handed_what_is_open(tc) {
            return;
        }
        tc.matcher.other_roads.on = true;
        let made = self.later(tc, self.first_steps + A_LOOK, &self.plan(), false);
        tc.matcher.other_roads.on = false;
        if let Some(Ok(made)) = made
            && let Some(left) = made.left().filter(|_| !made.is_idle() && may(tc))
        {
            let stands = |tc: &mut Tc| {
                only_element(tc, left).is_some()
                    || standing.is_idle() && tc.refl(tc.cx, whole).is_none()
            };
            if self.serves(&made) || tc.a_look(A_LOOK, stands) == Some(true) {
                *standing = made;
            }
        }
    }

    /// Whether a bare call may close by a last try.
    pub fn may_try_last(&self, tc: &mut Tc) -> bool {
        self.closes()
            && nothing_is_open(tc)
            && tc.may_try_again()
            && tc.may_answer_last(Some(self.whole))
    }

    /// The one element of what is left; if nothing was rewritten, first the constant path (`true`).
    fn last_try(&self, tc: &mut Tc, after: &Attempt) -> Option<(Tm, bool)> {
        let left = after.left().filter(|_| self.may_try_last(tc))?;
        let proof = |tc: &mut Tc| {
            let path = (after.is_idle() && !may_be_a_loop(tc, left)).then(|| tc.refl(tc.cx, left));
            let path = path.flatten().map(|it| (it, true));
            path.or_else(|| Some((only_element(tc, left)?, false)))
        };
        tc.a_later_step(A_LOOK, proof)?
    }

    fn answer(&mut self, tc: &mut Tc, standing: Attempt) -> Res<Made> {
        let cx = tc.cx;
        self.tells_of_the_rounds(tc, &standing);
        let (turns, left) = match &standing.came {
            Ok((turns, left)) => (turns, *left),
            Err(short) => return Err(self.cut_short(tc, &standing, short)),
        };
        if turns.is_empty() {
            let Some((proof, a_path)) = self.last_try(tc, &standing) else {
                return Err(self.nothing_was_rewritten(tc, &standing));
            };
            let a_path = vec![("a_path", Part::Flag(a_path))];
            tc.note(tc.at, "simp-used-no-entry", a_path);
            return Ok(Made::of(proof));
        }
        self.tells_what_served(tc, &standing);
        // What others read is written out, so that what a rewrite has let fire under a binder is computed in the text too.
        let written = |tc: &mut Tc, kept: &mut Kept| {
            let left = kept.written.of(tc, cx, (left, Val::NONE), How::Folded);
            tc.m.eval_in(cx.env, left)
        };
        let made = match (self.subject, self.rest) {
            (Some(h), _) => Made {
                term: tc.carried_on(turns, h),
                ty: Some(written(tc, &mut self.kept)),
            },
            (None, Some(text)) => {
                self.tells_later(tc, &standing, text);
                let left = written(tc, &mut self.kept);
                let rest = tc.rest(text, Some(left));
                Made::of(tc.carried_back(cx, turns, self.level, (rest, 1)))
            }
            (None, None) => {
                let last = |tc: &mut Tc| Some(self.last_try(tc, &standing)?.0);
                let Some(proof) = standing.seen.closed.or_else(|| last(tc)) else {
                    return Err(self.left_open(tc, &standing, left));
                };
                Made::of(tc.carried_back(cx, turns, self.level, (proof, 0)))
            }
        };
        self.tells_what_is_shut(tc, &standing);
        Ok(made)
    }
}

/// Whether the fact is the term `h` as it is written, or the name that `h` applies.
fn is_itself(tc: &mut Tc, fact: &Equation, h: Tm) -> bool {
    match fact.of.lemma {
        Lemma::Def(_, d) => (tc.m.terms.def(tc.m.terms.head_of(h))).is_some_and(|it| it.0 == d),
        Lemma::Term(t) => Written::default().alike(tc, t, h),
        Lemma::Con(_) => false,
    }
}

/// The element of a type that has just one by η, if all its fields can be written here.
fn only_element(tc: &mut Tc, ty: Val) -> Option<Tm> {
    let it = tc.m.only_element(tc.cx.depth, ty)?;
    can_be_written(tc, tc.cx.depth, ty, &mut Set::default()).then_some(it)
}

fn can_be_written(tc: &mut Tc, depth: u32, ty: Val, seen: &mut Set<Val>) -> bool {
    tc.m.deeper();
    let ty = tc.m.force(ty);
    if !seen.insert(ty) {
        return true;
    }
    if let View::Pi(..) = tc.m.view(ty) {
        let dom = tc.m.pi_dom(ty);
        let x = tc.m.variable(depth, dom).1;
        let cod = tc.m.pi_cod(ty, x);
        return can_be_written(tc, depth + 1, cod, seen);
    }
    let declared = fields::declared_record(tc.m, ty);
    if declared.is_some_and(|r| fields::private_field(tc, r).is_some()) {
        return false;
    }
    let Some((mut at, types, _)) = tc.m.record_fields(ty) else {
        return true;
    };
    (types.iter().zip(depth..)).all(|(&field, depth)| {
        let field = tc.m.eval_in(at, field);
        let x = tc.m.variable(depth, field).1;
        at = tc.m.push_on(at, x);
        can_be_written(tc, depth + 1, field, seen)
    })
}

fn nothing_is_open(tc: &Tc) -> bool {
    tc.m.open_blanks() == [0; 2]
}

/// Whether the goal is no statement at sight and, under its binders and paths, lies in a universe, in a type of squares or cubes, or in
/// a data type with path constructors, none of which has a recursive field. There the constant path is one choice among others.
pub(super) fn may_be_a_loop(tc: &mut Tc, goal: Val) -> bool {
    let (mut cx, mut ty) = (tc.cx, goal);
    let may = loop {
        (cx, ty) = tc.under_its_arguments(cx, ty, &[]);
        ty = tc.m.force(ty);
        match tc.m.view(ty) {
            View::Ext(1, ..) => {
                let (inner, i) = tc.m.assume(cx, Val::INTERVAL);
                let i = tc.m.run_of(&[i]);
                (cx, ty) = (inner, tc.m.family(ty, i));
            }
            View::Ext(..) | View::Type(_) => break true,
            View::Data(d, ..) => {
                let mut paths = tc.m.data(d).cons.iter().filter(|it| it.dims > 0).peekable();
                let plain = |it: &Field| matches!(it, Field::Ext(_));
                break paths.peek().is_some() && paths.all(|it| it.fields.iter().all(plain));
            }
            _ => break false,
        }
    };
    may && !tc.is_a_statement(tc.cx, goal)
}
