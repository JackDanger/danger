// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls through which a value computes (its way), and the one at which a reading stops and which it shows.

use super::{Made, Passed, Reading, Shown};
use crate::Tc;
use crate::matcher::{Frame, Way};
use antt_values::{DefId, Kind, Levels, Tag, Val, View};
use std::mem::discriminant;
use std::rc::Rc;

/// A call of the way at which a reading may stop: any but a step of compiled code, or the holder of a sealed constant's body.
#[derive(Clone, Copy)]
struct Link {
    /// its index in `way.calls`
    at: usize,
    node: Val,
    def: DefId,
    made: Made,
    /// the index in `way.over` of the innermost frame over it, and the number of frames over it, each argument counted
    over: usize,
    frames: usize,
    /// the length of [`Course::told`] when it was met
    told: usize,
}

/// The way of a value, as far as a reading has followed it.
pub(super) struct Course {
    way: Rc<Way>,
    /// the value, if `way` is the one that the matcher keeps for it
    of: Option<Val>,
    /// how many calls of the way have been read, and the head form once all have
    read: usize,
    end: Option<Val>,
    links: Vec<Link>,
    /// for each entry of `way.over`, of that frame and those outside it: whether one is an eliminator, and how many are not applications
    marks: Vec<(bool, u32)>,
    fired: bool,
    /// a call that waits under an eliminator was opened
    hides: bool,
    /// calls that are charged besides those read: they lie beyond the link at which the reading stops
    further: u64,
    /// the definitions that are reported as opened
    told: Vec<DefId>,
    /// the link that is opened by a clause, and what it reads as
    clause: Option<(usize, Val)>,
    passed: Vec<Passed>,
}

/// The index of the link at which a reading stops, and whether it waits. `None`: it goes to the end, or on from [`Course::clause`].
pub(super) type Stop = Option<(usize, bool)>;

/// What the way has come to, in the plain reading.
#[derive(Clone, Copy, PartialEq)]
enum Outcome {
    Waits,
    Fired,
    AFunction,
    /// the call only stands for the end, as an abbreviation does
    StandsFor,
}

fn no_way() -> Rc<Way> {
    Rc::new(Way {
        calls: Vec::new(),
        over: vec![(Val::NONE, 0, 0)],
        kept: 1,
        end: None,
        by_name: Default::default(),
    })
}

impl Course {
    /// Reads up to the first link. The computed reading builds a way of its own, since it may go on from what a call came to by itself.
    pub fn from(tc: &mut Tc, v: Val, how: Reading) -> Course {
        let mut it = Course {
            way: no_way(),
            of: (!how.computed).then_some(v),
            read: 0,
            end: None,
            links: Vec::new(),
            marks: vec![(false, 0)],
            fired: false,
            hides: false,
            further: 0,
            told: Vec::new(),
            clause: None,
            passed: Vec::new(),
        };
        it.goes_on(tc, (v, v), 0);
        it
    }

    /// The next call, and the innermost frame over it; none at the end. `from` and `over` are for [`Tc::down`], on a way of its own.
    fn next(&mut self, tc: &mut Tc, from: (Val, Val), over: usize) -> Option<(Val, usize)> {
        match self.of {
            Some(_) if self.read < self.way.calls.len() || self.way.end.is_some() => {}
            Some(v) => {
                // (dropped first, so that the matcher's way is not shared while it grows)
                self.way = no_way();
                self.way = tc.way(v, self.read + 1);
            }
            None => {
                let way = Rc::get_mut(&mut self.way).expect("its own");
                way.end = tc.down(way, from, over);
            }
        }
        for &(frame, outer, _) in self.way.over[..self.way.kept].iter().skip(self.marks.len()) {
            let (kind, (elim, others)) = (tc.m.kind(frame), self.marks[outer]);
            let other = kind != Kind::App;
            (self.marks).push((elim || kind == Kind::Elim, others + u32::from(other)));
        }
        let next = self.way.calls.get(self.read).copied();
        self.end = self.way.end.filter(|_| next.is_none());
        let (mut node, mut over) = next?;
        self.read += 1;
        // (a function that was projected or returned has its arguments over it as a frame: they join the call)
        while let (frame, outer, 1..) = self.way.over[over]
            && [tc.m.kind(frame), tc.m.kind(node)] == [Kind::App, Kind::Call]
        {
            (node, over) = (tc.m.apps(node, tc.m.parts(frame).from(1).iter()), outer);
        }
        Some((node, over))
    }

    /// Reads up to the next link, or to the end.
    fn goes_on(&mut self, tc: &mut Tc, mut from: (Val, Val), mut over: usize) {
        while let Some((node, under)) = self.next(tc, from, over) {
            let def = tc.def_called(node);
            let made = tc.made(def);
            // (a sealed constant and the definition that holds its body are one call)
            let sealed = Some(from.1).filter(|&it| it != node && it.tag() == Tag::Call);
            let holds = sealed.is_some_and(|it| tc.holder(tc.def_called(it)) == Some(def));
            over = under;
            if made != Made::Step && !holds {
                return self.links.push(Link {
                    at: self.read - 1,
                    node,
                    def,
                    made,
                    over,
                    frames: self.way.over[over].2,
                    told: self.told.len(),
                });
            }
            from = self.unfolded(tc, node, made);
        }
    }

    /// What [`Course::next`] goes on from. The matcher's way needs nothing.
    fn unfolded(&mut self, tc: &mut Tc, node: Val, made: Made) -> (Val, Val) {
        if matches!(made, Made::Shared | Made::Step) {
            tc.may_name_cases(node);
        }
        match self.of {
            Some(_) => (Val::NONE, Val::NONE),
            None => (tc.m.step(node), node),
        }
    }

    /// Unfolds the last link, and reads on.
    fn opens(&mut self, tc: &mut Tc) {
        let last = self.links[self.links.len() - 1];
        if matches!(last.made, Made::Text | Made::Shared) {
            self.told.push(last.def);
        }
        let from = self.unfolded(tc, last.node, last.made);
        self.goes_on(tc, from, last.over);
    }

    fn is_eliminated(&self, it: Link) -> bool {
        self.marks[it.over].0
    }

    /// A frame other than an application stands over it.
    fn is_taken_apart(&self, it: Link) -> bool {
        self.marks[it.over] != (false, 0)
    }

    /// The frames from entry `inner` of `way.over` outward, short of entry `outer`.
    fn between(&self, mut inner: usize, outer: usize) -> impl Iterator<Item = Val> {
        let floor = self.way.over[outer].2;
        std::iter::from_fn(move || {
            let (frame, next, count) = self.way.over[inner];
            inner = next;
            (count > floor).then_some(frame)
        })
    }

    /// Link `k` is by cases, its body has put an eliminator on one of its arguments, and that argument is stuck.
    fn waits_on_an_argument(&mut self, tc: &mut Tc, k: usize, how: Reading) -> bool {
        tc.m.meter.probe();
        let (call, next) = (self.links[k], self.links[k + 1]);
        let args = tc.m.parts(call.node).from(1);
        let mut found = None;
        for frame in self.between(next.over, call.over) {
            if tc.m.kind(frame) == Kind::Elim {
                let on = tc.m.below(frame);
                found = found.or(args.iter().any(|a| tc.as_known(a) == on).then_some(on));
            }
        }
        let Some(on) = found.filter(|_| tc.is_by_cases(call.node)) else {
            return false;
        };
        let stuck = tc.m.force(on).stuck();
        if stuck {
            self.further = tc.calls_on_the_way(on, how).saturating_sub(1);
        }
        stuck
    }

    /// How many of the frames over the link are still the outermost frames of the end, each argument counted.
    /// Eliminators are compared by their cases, projections by their labels, the others by kind alone.
    fn standing(&self, tc: &mut Tc, link: Link, end: Val) -> usize {
        let over = Vec::from_iter(self.between(link.over, 0));
        let (mut v, mut args, mut count) = (end, 0, 0);
        for &frame in over.iter().rev() {
            let kind = tc.m.kind(frame);
            if !(tc.m.is_frame(v) && tc.m.kind(v) == kind) {
                break;
            }
            let mut more = 1;
            match kind {
                Kind::App => {
                    let has = tc.m.parts(v).len() - 1 - args;
                    more = tc.m.parts(frame).len() - 1;
                    if has < more {
                        return count + has;
                    }
                    args = if has > more { args + more } else { 0 };
                }
                Kind::Proj if tc.m.aux(v) != tc.m.aux(frame) => break,
                Kind::Elim if !same_cases(tc, v, frame) => break,
                _ => {}
            }
            count += more;
            if args == 0 {
                v = tc.m.below(v);
            }
        }
        count
    }

    /// Beneath the frames over the link, the end takes apart what begins as a stuck argument of the link does: the same head, under
    /// frames of the same kinds and labels. An argument is computed for this only if it may name that head.
    fn ends_on_an_argument(&self, tc: &mut Tc, last: Link, end: Val) -> bool {
        let Some(whole) = tc.spine(end) else {
            return false;
        };
        let own = &whole.frames[..whole.frames.len().saturating_sub(last.frames)];
        let Some(most) = own.iter().rposition(|it| !matches!(it, Frame::App(_))) else {
            return false;
        };
        let begins = |tc: &mut Tc, a: Val| {
            let Some(its) = Some(a).filter(|a| a.stuck()).and_then(|a| tc.spine(a)) else {
                return false;
            };
            let constant = |tc: &mut Tc, v: Val| match tc.m.view(v) {
                View::Rigid(d, ..) => Some((d.0, tc.m.levels_at(v))),
                View::Blank(b, _) => Some((b.0, Levels(u32::MAX))),
                _ => None,
            };
            let same = its.head == whole.head
                || constant(tc, its.head).is_some_and(|it| constant(tc, whole.head) == Some(it));
            same && its.frames.len() <= most
                && its.frames.iter().zip(own).all(|both| match both {
                    (Frame::Proj(a), Frame::Proj(b)) => a == b,
                    (a, b) => discriminant(a) == discriminant(b),
                })
        };
        let args = tc.m.parts(last.node).from(1);
        let known = args.iter().any(|a| {
            let a = tc.as_known(a);
            begins(tc, a)
        });
        let may_name = |a: Val| whole.head.flags() & !a.flags() == 0 && a.waits();
        known
            || args.iter().filter(|&a| may_name(a)).any(|a| {
                let a = tc.m.force(a);
                begins(tc, a)
            })
    }

    /// The plain reading, or with `held` the one that opens only what fires. Of the calls since the last one that fired, it shows the
    /// last, unless the list names it; with `held`, the first that the list does not name.
    pub fn plain(&mut self, tc: &mut Tc, how: Reading) -> Stop {
        tc.m.meter.probe();
        let mut waits = false;
        while self.end.is_none() && !waits {
            let k = self.links.len() - 1;
            self.opens(tc);
            let may = self.end.is_none() && self.may_be_shown(self.marks[self.links[k].over]);
            waits = may && self.waits_on_an_argument(tc, k, how);
        }
        let constant = self.end.and_then(|end| self.over_a_constant(tc, end));
        let outcome = match constant {
            _ if waits => Outcome::Waits,
            Some((false, 0)) => Outcome::StandsFor,
            Some(_) => Outcome::Waits,
            None => self.outcome(tc, how),
        };
        let (since, all) = self.candidates(tc, constant);
        self.fired = outcome == Outcome::Fired || since > 0;
        let listed = |k: usize| {
            self.links
                .get(k)
                .is_some_and(|it| how.opened.contains(&it.def))
        };
        let shown = match outcome {
            Outcome::Fired => None,
            _ if how.held => all.iter().copied().find(|&k| !listed(k)),
            Outcome::StandsFor => None,
            _ => all.last().copied().filter(|&k| !listed(k)),
        };
        let waits = outcome == Outcome::Waits;
        // (where none is shown, a round shows a call that waits under an eliminator, and other walks open it)
        let mut later = since..self.links.len();
        let beneath = later.find(|&k| waits && self.is_eliminated(self.links[k]));
        match shown.or(beneath.filter(|_| how.round)) {
            Some(at) if at < self.links.len() => return Some((at, waits)),
            // (the constant at the end)
            Some(_) => return None,
            None => self.hides = beneath.is_some(),
        }
        while self.end.is_none() {
            self.opens(tc);
        }
        if let Some(hidden) = beneath.filter(|_| all.is_empty()) {
            self.told.truncate(self.links[hidden].told);
        }
        let mut all = 0..self.links.len();
        self.clause = all.find_map(|k| Some((k, self.by_a_clause(tc, (k, self.end?), how)?)));
        None
    }

    /// By the marks of a call: no eliminator stands over it, and no more frames other than applications than over the first link.
    fn may_be_shown(&self, (eliminated, others): (bool, u32)) -> bool {
        let first = self.links.first();
        !eliminated && first.is_none_or(|it| others <= self.marks[it.over].1)
    }

    /// The link since which nothing has fired, and the calls from there on that may be shown; a constant at the end counts as one more
    /// link. Something has fired between two such calls if a link lies between them, if the later has fewer eliminations over it, or if
    /// the earlier is by cases.
    fn candidates(&self, tc: &mut Tc, constant: Option<(bool, u32)>) -> (usize, Vec<usize>) {
        let marks = self.links.iter().map(|it| self.marks[it.over]);
        let marks = Vec::from_iter(marks.chain(constant));
        let all =
            (marks.into_iter().enumerate().rev()).filter(|it| it.0 == 0 || self.may_be_shown(it.1));
        let (mut shown, mut later) = (Vec::new(), None);
        for (k, (eliminated, others)) in all {
            if let Some((next, fewer)) = later
                && (next > k + 1 || fewer < others || tc.is_by_cases(self.links[k].node))
            {
                shown.reverse();
                return (next, shown);
            }
            let case = self.links.get(k).is_some_and(|it| it.made == Made::Case);
            shown.extend((!case && !eliminated).then_some(k));
            later = Some((k, others));
        }
        shown.reverse();
        (0, shown)
    }

    /// What the last link has come to.
    fn outcome(&self, tc: &mut Tc, how: Reading) -> Outcome {
        let (Some(end), Some(&last)) = (self.end, self.links.last()) else {
            return Outcome::StandsFor;
        };
        let waits = |it| if it { Outcome::Waits } else { Outcome::Fired };
        let (stuck, taken_apart) = (end.stuck(), self.is_taken_apart(last));
        if tc.is_a_function(end) {
            Outcome::AFunction
        } else if stuck && taken_apart {
            let stand = self.standing(tc, last, end) == last.frames;
            waits(stand && (self.is_eliminated(last) || self.is_stuck_alone(tc, last, end)))
        } else if stuck && tc.is_by_cases(last.node) && tc.is_taken_apart(end) {
            waits(self.ends_on_an_argument(tc, last, end))
        } else if !stuck && (taken_apart || how.held && tc.is_by_cases(last.node)) {
            Outcome::Fired
        } else {
            Outcome::StandsFor
        }
    }

    /// The link is stuck by itself, and the end has as many frames as its head form and those over the link together.
    fn is_stuck_alone(&self, tc: &mut Tc, it: Link, end: Val) -> bool {
        let alone = tc.m.force(it.node);
        let frames = |tc: &mut Tc, v| tc.spine(v).map(|it| it.frames.len());
        tc.is_stuck(alone) && frames(tc, alone).map(|n| n + it.frames) == frames(tc, end)
    }

    /// What link `k` reads as by a clause of its function, if the end of the whole value still holds a match of that.
    fn by_a_clause(&self, tc: &mut Tc, (k, end): (usize, Val), how: Reading) -> Option<Val> {
        tc.m.meter.probe();
        let it = self.links[k];
        let may = !self.is_eliminated(it) && tc.reads_by_clauses(it.node, how);
        may.then_some(())?;
        let key = (it.node, tc.ways.key(tc.m.moves(), how));
        let known = tc.ways.by_clauses.get(&key).copied();
        let fits = known.map_or_else(|| tc.clause_that_fits(it.node).is_some(), |it| it.is_some());
        (fits && tc.keeps_a_match(it.node, end)).then_some(())?;
        known.unwrap_or_else(|| {
            let it = tc.by_its_clause(it.node, how);
            tc.ways.by_clauses.insert(key, it);
            it
        })
    }

    /// If the end is stuck on a constant that does not unfold, and that is not the last link's own: the marks of the frames over it.
    fn over_a_constant(&self, tc: &mut Tc, end: Val) -> Option<(bool, u32)> {
        let head = end.stuck().then(|| tc.head_of(end))?;
        let operation = |it: &Link| tc.m.kind(it.node) == Kind::Op && it.def.0 == tc.m.aux(head);
        let link = self.links.last().is_some_and(operation);
        (tc.m.kind(head) == Kind::Rigid && !link).then_some(())?;
        let (mut frame, mut others) = (end, 0);
        while frame != head {
            others += u32::from(tc.m.kind(frame) != Kind::App);
            frame = tc.m.below(frame);
        }
        Some((tc.m.is_eliminated(end), others))
    }

    /// The computed reading of `whole`. It stops at the first link that is stuck by itself under an elimination, or whose own match
    /// waits and which the list does not name. The others are opened, by a clause where the reading allows it.
    pub fn computed(&mut self, tc: &mut Tc, whole: Val, how: Reading) -> Stop {
        tc.m.meter.probe();
        let end = tc.m.force(whole);
        let stuck = tc.is_stuck(end) && tc.is_taken_apart(end);
        let may_stay = stuck || tc.is_a_function(end);
        while self.end.is_none() {
            let k = self.links.len() - 1;
            let it = self.links[k];
            let may = !how.opened.contains(&it.def) && matches!(it.made, Made::Text | Made::Where);
            let taken_apart = self.is_taken_apart(it);
            if taken_apart {
                let alone = tc.m.force(it.node);
                if stuck && tc.is_stuck(alone) {
                    self.further = tc.calls_on_the_way(it.node, how).saturating_sub(1);
                    return Some((k, true));
                }
            } else if may
                && may_stay
                && let Some(further) = tc.waits(it.node, how)
            {
                self.further = further;
                return Some((k, true));
            }
            if taken_apart && (self.is_eliminated(it) || !how.by_clauses) {
                // (the call is read by itself, and if it comes to no call the way goes on from there)
                let by_clauses = false;
                let alone = tc.read(it.node, Reading { by_clauses, ..how });
                if alone.call.is_none() {
                    let told = &mut self.told;
                    let new = |d: &DefId| !told.contains(d);
                    let new = Vec::from_iter(alone.through.iter().copied().filter(new));
                    told.extend(new);
                    self.goes_on(tc, (alone.v, alone.v), it.over);
                    continue;
                }
            }
            self.clause = self.by_a_clause(tc, (k, end), how).map(|it| (k, it));
            if may && how.by_clauses && !taken_apart {
                self.passed.push(Passed {
                    call: tc.whole_at(&self.way, it.at),
                    by_a_clause: self.clause.is_some(),
                    through: it.told,
                });
            }
            if self.clause.is_some() {
                self.told.push(it.def);
                break;
            }
            self.opens(tc);
        }
        None
    }

    /// What is shown where the reading has stopped.
    pub fn shown(mut self, tc: &mut Tc, how: Reading, at: Stop) -> Shown {
        tc.m.meter.probe();
        if let Some((k, clause)) = self.clause {
            let frames = self.between(self.links[k].over, 0);
            let whole = frames.fold(clause, |v, frame| tc.m.replay(frame, v));
            let whole = tc.m.open(whole);
            let (goes_on, rest) = (whole.waits(), tc.read_in_part(whole, how));
            if !goes_on {
                self.told.extend(&*rest.through);
            }
            return Shown {
                rest: goes_on.then_some(whole),
                through: self.told.into(),
                passed: self.passed.into(),
                opened: true,
                fired: true,
                calls: rest.calls + self.read as u64,
                ..rest
            };
        }
        let Some((k, waits)) = at else {
            let end = self.end.expect("the end");
            let bare = match self.over_a_constant(tc, end).is_some() {
                true => tc.at_rest(end, how),
                false => Shown::as_it_is(end),
            };
            self.told.extend(&*bare.through);
            return Shown {
                through: self.told.into(),
                opened: self.read > 0,
                passed: self.passed.into(),
                fired: self.fired,
                may_hide: self.hides || bare.may_hide,
                calls: self.read as u64 + bare.calls,
                ..bare
            };
        };
        let it = self.links[k];
        let stuck = waits && !self.is_eliminated(it);
        Shown {
            v: tc.whole_at(&self.way, it.at),
            call: Some(it.node),
            through: self.told[..it.told].into(),
            opened: it.at > 0,
            passed: self.passed.into(),
            may_hide: !how.computed,
            kept: (stuck && !how.computed && it.made == Made::Text).then_some(it.def),
            fired: self.fired,
            calls: self.read as u64 + self.further,
            names: [].into(),
            rest: None,
            stuck,
        }
    }
}

fn same_cases(tc: &mut Tc, a: Val, b: Val) -> bool {
    let [a, b] = [a, b].map(|it| tc.m.open(tc.m.part(it, 1)));
    a == b
}
