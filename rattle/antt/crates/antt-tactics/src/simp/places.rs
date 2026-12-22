// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One walk of a round by paths: what is put at each place, and the goal that is left.

use super::apply::{Instance, Place};
use super::rounds::{Fired, Means, may_name};
use crate::lemma::Lemma;
use crate::matcher::{Frame, Last};
use crate::no::Res;
use crate::rules::{Equation, Gives, Lists, Round, Rules};
use crate::tc::{RIGID, Tc};
use crate::walk::{self, Here, How, Quiet, Way};
use crate::written::How::Letter;
use antt_values::{Cx, Machine, Map, Node, Set, Subst, Tm, Val, View};
use std::cell::Cell;

/// All that decides how equations are matched at a place, but for function parts and the reading under binders, which goes on only
/// from a fit.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Reading {
    round: Round,
    on: Means,
    /// at what has fired, late, by other roads, a last try, η held back, numerals peeled, look-ups left out
    switches: [bool; 7],
}

/// What walks remember for later ones.
#[derive(Default)]
pub struct Kept {
    /// Subtrees that a later walk in the same reading may skip: the note to hand back, and `true` if that covers function parts.
    quiet: Map<(Quiet, Reading), (u8, bool)>,
    /// The values (with their types, and whether they are stuck calls) at which no equation is a step, wherever they stand: whether one
    /// fitted, whether the order was asked, and whether the reasons were told.
    idle: Map<((Val, Val, bool), Reading), [bool; 3]>,
    /// how many fits were no step, or not smaller, by what the place alone shows
    in_vain: u64,
    /// the lists are those under a face, where the above does not hold
    faced: bool,
    /// the call's own lists under the faces met
    under: Map<Subst, Lists>,
    /// of each equation
    between: Vec<Between>,
}

/// What a walk goes over.
#[derive(Clone, Copy)]
pub struct Over {
    /// the goal's context with the round's dimension
    pub line: Cx,
    pub goal: Val,
    pub round: Round,
    /// as `walk::How` has it
    pub not_inside: Option<u64>,
    /// the count of steps before the first walk
    pub began: u64,
}

/// How a walk differs from the round's first.
#[derive(Default)]
pub struct Again {
    pub frozen: Set<Way>,
    /// these two as the walk takes them
    pub apart: bool,
    pub plain: bool,
}

pub struct Walked {
    /// the goal rebuilt, under the round's dimension; not yet checked
    pub body: Tm,
    /// in the order of the walk
    pub fired: Vec<Fired>,
    pub round: walk::Round,
    /// the body as the walk gave it, with the numbers of places, and which places have one
    numbered: (Tm, Vec<bool>),
}

/// What answers the walk.
struct Asked<'r> {
    rules: &'r mut Rules,
    over: Over,
    again: &'r Again,
    reading: Reading,
    fired: Vec<Fired>,
    /// those of `fired`, with their depths, since two places may have the same
    proofs: Set<(Tm, u32)>,
    /// the lists under the faces met
    faced: Map<Subst, Lists>,
    /// which function parts some equation may fit: of terms, of paths
    parts: [bool; 2],
    /// how many places were left alone, which a later round tries again
    left_alone: Cell<u64>,
    /// `stirred` when the walk began
    began: u64,
}

impl Asked<'_> {
    /// Function parts are places, or this round may be the one to tell whether they are wanted.
    fn looks_at_parts(&self) -> bool {
        let rounds = &self.rules.rounds;
        rounds.on.parts || self.fired.is_empty() && rounds.asks_for_parts()
    }

    /// The first equation that is a step at the place.
    fn first(&mut self, tc: &mut Tc, here: &Here) -> Res<Option<(usize, Place, Instance)>> {
        let rules = &mut *self.rules;
        let key = ((here.v, here.ty, here.stuck_call), self.reading);
        let top = rules.rounds.depth == 0;
        let kept =
            !(here.inside || here.part.is_some() || rules.rewrites || rules.kept.places.faced);
        if let Some(&[fitted, ordered, told]) = rules.kept.places.idle.get(&key)
            && kept
            && (told || !top)
        {
            rules.kept.stirred += u64::from(fitted);
            rules.rounds.wanted.computed |= ordered;
            return Ok(None);
        }
        let before = (rules.kept.stirred, rules.kept.places.in_vain);
        let wanted = std::mem::take(&mut rules.rounds.wanted.computed);
        let first = self.among_those_that_may_fit(tc, here);
        let rules = &mut *self.rules;
        let ordered = rules.rounds.wanted.computed;
        rules.rounds.wanted.computed |= wanted;
        let fitted = rules.kept.stirred - before.0;
        if kept && matches!(first, Ok(None)) && fitted == rules.kept.places.in_vain - before.1 {
            (rules.kept.places.idle).insert(key, [fitted > 0, ordered, top]);
        }
        first
    }

    fn among_those_that_may_fit(
        &mut self,
        tc: &mut Tc,
        here: &Here,
    ) -> Res<Option<(usize, Place, Instance)>> {
        let rules = &mut *self.rules;
        let (equations, heads) = (rules.has.equations.clone(), tc.heads(None, here.v));
        let put_off = Cell::new(false);
        let late = || {
            let reads = rules.reads_late();
            put_off.update(|was| was || !reads);
            reads
        };
        let late = rules.rewrites.then_some(&late as &dyn Fn() -> bool);
        let mut may = equations.may_fit(tc, self.over.round, (&heads, here.stuck_call), late);
        rules.kept.stirred += u64::from(put_off.get());
        if let Some(a_path) = here.part.filter(|_| heads.last != Last::Any) {
            may.retain(|&n| match rules.kept.places.between[n] {
                Between::Any => equations[n].heads.as_many_arguments(&heads),
                it => it.may_be(a_path),
            });
        }
        let at = Place {
            cx: here.cx,
            v: here.v,
            ty: here.ty,
            part: here.part,
            inside: here.inside,
        };
        for n in may {
            if let Some(by) = rules.tried_at(tc, n, &at, self.fired.is_empty())? {
                return Ok(Some((n, at, by)));
            }
        }
        Ok(None)
    }
}

impl walk::Rules for Asked<'_> {
    fn at(&mut self, tc: &mut Tc, here: &Here) -> Res<Option<Tm>> {
        if tc.steps() > self.rules.breaks_off_at() {
            self.rules.gives_up();
        }
        if self.rules.is_stopped() {
            self.rules.kept.stirred += 1;
            return Ok(None);
        }
        tc.matcher.lacked += u32::from(here.inside);
        let faced = (here.face != 0 && tc.assumes_of_the_call(here.under)).then(|| {
            let under = self.faced.remove(&here.under);
            let under = under.unwrap_or_else(|| self.rules.has.under(tc, here.under));
            std::mem::replace(&mut self.rules.has, under)
        });
        let was = (self.rules.under_a_face, self.rules.kept.places.faced);
        self.rules.under_a_face |= here.face != 0;
        self.rules.kept.places.faced |= faced.is_some();
        let first = self.first(tc, here);
        (self.rules.under_a_face, self.rules.kept.places.faced) = was;
        let is_faced = faced.is_some();
        if let Some(has) = faced {
            let under = std::mem::replace(&mut self.rules.has, has);
            self.faced.insert(here.under, under);
        }
        let Some((equation, at, by)) = first? else {
            return Ok(None);
        };
        let dim = tc.var(here.cx, self.over.line.depth - 1);
        let met = !self.proofs.insert((by.proof, here.cx.depth));
        // (under a face one proof may have another end)
        let mark = (self.again.apart || met || is_faced).then_some(self.fired.len());
        let put = super::alone::put(tc, by.proof, dim, mark);
        // (a term is read at its far end, so that a path which is written out leaves no redex)
        let to = match self.rules.has.equations[equation].of.lemma {
            Lemma::Term(_) => {
                let path = tc.m.eval_in(here.cx.env, by.proof);
                tc.m.ext_at(path, &[self.over.far_end()])
            }
            _ => by.to,
        };
        let end = (self.rules.kept.written).of(tc, here.cx, (to, here.ty), Letter);
        self.fired.push(Fired {
            equation,
            at,
            way: here.way,
            around: usize::MAX,
            by,
            put,
            end,
        });
        Ok(Some(put))
    }

    fn tries_parts(&self, a_path: bool) -> bool {
        self.parts[usize::from(a_path)] && self.looks_at_parts()
    }

    fn frozen(&self, way: Way) -> bool {
        let frozen = self.again.frozen.contains(&way);
        self.left_alone.update(|n| n + u64::from(frozen));
        frozen
    }

    fn counts(&self) -> (u64, u32) {
        let rules = &self.rules;
        let inner = rules.rounds.depth > 0;
        (rules.kept.asked, if inner { rules.left.1 } else { 0 })
    }

    fn again(&mut self, asked: bool, fits: u32) {
        // (the value that is served may be one beneath which something fitted)
        let stirred = self.stirred() != self.began;
        let rules = &mut *self.rules;
        rules.kept.asked += u64::from(asked);
        rules.kept.stirred += u64::from(stirred);
        if rules.rounds.depth > 0 && !rules.rewrites {
            rules.counts(fits);
        }
    }

    fn stirred(&self) -> u64 {
        self.rules.kept.stirred + self.left_alone.get()
    }

    fn quiet(&mut self, at: Quiet, note: Option<u8>) -> Option<u8> {
        let parts = self.looks_at_parts();
        let Kept { quiet, faced, .. } = &mut self.rules.kept.places;
        if *faced {
            return None;
        }
        if let Some(note) = note {
            quiet.insert((at, self.reading), (note, parts));
            return None;
        }
        let known = quiet.get(&(at, self.reading));
        known.filter(|it| it.1 || !parts).map(|it| it.0)
    }
}

impl Rules {
    /// Rounds inside a condition or a search have nothing left to go on with.
    pub(super) fn is_stopped(&self) -> bool {
        self.spent && self.rounds.depth > 0
    }

    /// Equation `n` at the place, if the round in progress tries it there. `first`: the round has rewritten no other place yet.
    pub fn tried_at(
        &mut self,
        tc: &mut Tc,
        n: usize,
        at: &Place,
        first: bool,
    ) -> Res<Option<Instance>> {
        if self.barred.contains(&n) || !self.rounds.tries(n) {
            self.kept.stirred += 1;
            return Ok(None);
        }
        let held_back = self.by_eta.held_back;
        self.by_eta.held_back |= self.rounds.holds_eta_back(n, first);
        let before = (self.kept.asked, tc.look_ups(), self.kept.no_steps + 1);
        let noted = self.fit(tc, n, at);
        self.by_eta.held_back = held_back;
        let plain = (noted.as_ref()).is_some_and(|it| !(it.late || it.unread || it.shown_by_eta));
        let came = noted.map_or(Ok(None), |it| self.completed(tc, n, at, it));
        let alone = before == (self.kept.asked, tc.look_ups(), self.kept.no_steps);
        self.kept.places.in_vain += u64::from(plain && alone);
        came
    }

    /// `None`: nothing was rewritten, or the walk broke off (`gave_up`). It leaves the marks as they were.
    pub(super) fn walk(&mut self, tc: &mut Tc, over: Over, again: &Again) -> Res<Option<Walked>> {
        let (opened, on) = (self.opened.clone(), self.rounds.on);
        let how = How {
            opened: &opened,
            held: on.held,
            cases: on.cases,
            computed: on.computed,
            not_inside: over.not_inside,
            apart: again.apart,
            breaks_off_at: self.breaks_off_at(),
        };
        let switches = [
            self.at_what_fired.on,
            self.late.as_ref().is_none_or(|it| it.on),
            tc.matcher.other_roads.on,
            tc.matcher.last_try.on,
            self.by_eta.held_back,
            self.search.peels,
            over.not_inside.is_some(),
        ];
        let (round, top) = (over.round, self.rounds.depth == 0);
        let faced = top.then(|| std::mem::take(&mut self.kept.places.under));
        let mut asked = Asked {
            parts: self.may_fit_parts(tc, round),
            began: self.kept.stirred,
            rules: self,
            over,
            again,
            reading: Reading {
                round,
                on: Means { parts: false, ..on },
                switches,
            },
            fired: Vec::new(),
            proofs: Set::default(),
            faced: faced.unwrap_or_default(),
            left_alone: Cell::new(0),
        };
        let round = walk::round(tc, (over.line, over.goal), (how, again.plain), &mut asked)?;
        let (fired, faced) = (asked.fired, asked.faced);
        if top {
            self.kept.places.under = faced;
        }
        let wanted = &mut self.rounds.wanted;
        wanted.cases |= round.passed_cases;
        wanted.computed |= round.may_hide;
        if round.body.is_none() && tc.steps() > how.breaks_off_at {
            self.gives_up();
        }
        let body = round.body.filter(|_| !fired.is_empty());
        let numbered = |it: &Fired| matches!(tc.m.node(it.put), Node::Both(..));
        Ok(body.map(|body| Walked {
            numbered: (body, fired.iter().map(numbered).collect()),
            body,
            fired,
            round,
        }))
    }

    /// Whether some equation of the round may fit a function that is applied to a term; to dimensions.
    fn may_fit_parts(&mut self, tc: &mut Tc, round: Round) -> [bool; 2] {
        if self.rewrites {
            return [false; 2];
        }
        let (all, kept) = (&self.has.equations, &mut self.kept.places);
        if kept.between.is_empty() {
            kept.between = all.iter().map(|it| Between::of(tc, it)).collect();
        }
        let back = round == Round::Marked;
        let theirs = || (all.iter().zip(&kept.between)).filter(|it| it.0.back == back);
        [false, true].map(|a_path| theirs().any(|it| it.1.may_be(a_path)))
    }
}

/// What the two sides of an equation are, as far as function parts go.
#[derive(Clone, Copy)]
enum Between {
    Functions,
    Paths,
    Others,
    /// its arguments tell
    Any,
}

impl Between {
    fn of(tc: &mut Tc, it: &Equation) -> Between {
        if it.gives != Gives::Path {
            return Between::Others;
        }
        let ty = tc.m.force(it.ty);
        let stuck = match tc.m.view(ty) {
            View::Pi(..) => return Between::Functions,
            View::Ext(..) => return Between::Paths,
            _ if !ty.neutral() => return Between::Others,
            _ => tc.spine(ty),
        };
        let fixed = stuck.is_some_and(|it| match tc.m.view(it.head) {
            View::Var(l) => l < RIGID && !it.frames.iter().any(|f| matches!(f, Frame::ExtApp(_))),
            View::Rigid(..) => it.frames.iter().all(|f| matches!(f, Frame::App(_))),
            _ => false,
        });
        if fixed { Between::Others } else { Between::Any }
    }

    fn may_be(self, paths: bool) -> bool {
        match self {
            Between::Functions => !paths,
            Between::Paths => paths,
            Between::Others => false,
            Between::Any => true,
        }
    }
}

impl Walked {
    /// The end of the line at which the places are rewritten, as a type of the context before the dimension.
    pub(super) fn left(&self, tc: &mut Tc, over: Over) -> Val {
        let depth = over.line.depth;
        let (mut ends, mut by_number) = (Map::default(), Vec::new());
        for (it, numbered) in self.fired.iter().zip(&self.numbered.1) {
            let at_a_head = it.at.part.is_some() || self.round.waited_on.contains(&it.put);
            let end = match at_a_head {
                true => it.at.inferring(tc, it.end),
                false => it.end,
            };
            by_number.push((end, it.at.cx.depth));
            if !numbered {
                ends.insert((it.put, it.at.cx.depth), end);
            }
        }
        let line = match ends.len() == by_number.len() {
            true => self.body,
            false => self.numbered.0,
        };
        // (a term that is used again under more binders is found by its form under the fewest)
        let mut fewest: Option<Map<(Tm, u32), (Tm, u32)>> = None;
        let bared = |m: &mut Machine, t: Tm, at: u32| {
            let to = (at - m.terms.least(t).min(at)).max(depth);
            Some((m.moved_by(t, [at, to, to], &|_, _| None)?, to))
        };
        let body = tc.m.rewrite(line, &mut |m, t, under| {
            if !may_name(m, t, under) {
                return Some(t);
            }
            if let Node::Both(_, k) = m.node(t) {
                let (end, from) = by_number[m.terms.nat(k)? as usize];
                return Some(m.shift(end, depth + under - from));
            }
            let Node::ExtApp(_, &[dim]) = m.node(t) else {
                return None;
            };
            (m.terms.var(dim) == Some(under)).then_some(())?;
            let at = depth + under;
            if let Some(&end) = ends.get(&(t, at)) {
                return Some(end);
            }
            let fewest = fewest.get_or_insert_with(|| {
                let mut all = Map::default();
                for (&(put, from), &end) in ends.sorted() {
                    if let Some(key) = bared(m, put, from) {
                        let had = all.entry(key).or_insert((end, from));
                        *had = if from < had.1 { (end, from) } else { *had };
                    }
                }
                all
            });
            let end = bared(m, t, at).and_then(|key| fewest.get(&key));
            Some(match end {
                Some(&(end, from)) if from <= at => m.shift(end, at - from),
                _ => t,
            })
        });
        over.at_its_end(tc, body)
    }
}

impl Over {
    /// Look-ups inside `⦃ ⦄` are left out now, and were not when the round began.
    pub(super) fn is_overtaken(self, tc: &Tc) -> bool {
        self.not_inside.is_some_and(|it| self.began < it) && tc.matcher.lacked > 0
    }

    /// The end of the line to which the round leads.
    fn far_end(self) -> Val {
        match self.round {
            Round::Marked => Val::ZERO,
            _ => Val::ONE,
        }
    }

    /// A type under the round's dimension, at that end.
    pub(super) fn at_its_end(self, tc: &mut Tc, body: Tm) -> Val {
        let (end, outer) = (self.far_end(), tc.m.outer(self.line, self.line.depth - 1));
        if outer.env == tc.cx.env {
            tc.left(body, end)
        } else {
            tc.m.eval_with(outer.env, &[end], body)
        }
    }
}
