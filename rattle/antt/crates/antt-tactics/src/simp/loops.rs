// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What goes on for ever (s4 §4.13): a ring of rounds, a term that is put back inside its own result, and an equation that fits its own
//! result.
//!
//! The last two ask whether a place lies at or beneath a place of the round before, by walking the two lines side by side. What is put at
//! a place may let an elimination fire that waits on it, so the place counts as that elimination. All this is looked at only for an
//! equation that has run for enough rounds.

use super::apply::Place;
use super::once;
use super::rounds::{Fired, may_name};
use crate::matcher::{Binds, Key, Var, Vars};
use crate::no::Part;
use crate::rules::{Equation, Gives, Round, Rules};
use crate::tc::Tc;
use crate::walk::Way;
use crate::written::{How, Written, same_node};
use antt_values::{Cx, Map, Node, Set, Tm};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

/// A goal that comes back is noticed up to this many rounds later.
const RING: usize = 8;
/// After how many rounds a term that is put back is refused; and if one of them read under binders, or the equation nests.
const PUT_BACK: usize = 3;
const NESTED: usize = 8;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Ring,
    PutsBack(usize),
    Nests,
}

/// How rounds go on for ever, and by which equations.
#[derive(Clone, PartialEq)]
pub struct Endless {
    kind: Kind,
    by: Vec<usize>,
}

impl Endless {
    /// As a finding's `ForEver`.
    pub fn part(&self, rules: &Rules) -> Part {
        let entry = ("entry", rules.entry(self.by[0]));
        let rounds = |n: usize| ("rounds", Part::Number(n as i128));
        match self.kind {
            Kind::Ring if self.by.len() == 1 => Part::Form("ComputesBack", vec![entry]),
            Kind::Ring => {
                let text = |n: usize| rules.listed_as(n).whole;
                let first = |&(k, &n): &(usize, &usize)| {
                    (self.by[..k].iter()).all(|&earlier| text(earlier) != text(n))
                };
                let once = self.by.iter().enumerate().filter(first);
                let entries = Part::List(once.map(|it| rules.entry(*it.1)).collect());
                Part::Form("UndoOneAnother", vec![("entries", entries)])
            }
            Kind::PutsBack(n) => Part::Form("PutsItsOwnTermBack", vec![entry, rounds(n)]),
            Kind::Nests => Part::Form("FitsItsOwnResult", vec![entry, rounds(NESTED)]),
        }
    }
}

/// What is remembered of one rewrite of an earlier round.
struct Step {
    equation: usize,
    at: Place,
    proof: Tm,
    put: Tm,
    end: Tm,
    way: Way,
    around: usize,
}

/// What the steps of one run share: the equation, and, unless it nests, the instance and its depth. (Under more binders it is another
/// term, and more may be at hand.)
type Run = (usize, Option<(Tm, u32)>);

impl Step {
    /// Of a later step that stands where this one stood: its place is this one's result, or both are function parts.
    fn leads_to(&self, tc: &mut Tc, written: &mut Written, later: &Step) -> bool {
        let (at, depth) = (later.at, self.at.cx.depth.max(later.at.cx.depth));
        self.at.part.is_some() && at.part.is_some() || {
            let place = written.of(tc, at.cx, (at.v, at.ty), How::Letter);
            let place = tc.m.shift(place, depth - at.cx.depth);
            let result = tc.m.shift(self.end, depth - self.at.cx.depth);
            written.alike(tc, result, place)
        }
    }

    fn key(&self, nests: bool) -> Run {
        let instance = (self.proof, self.at.cx.depth);
        (self.equation, (!nests).then_some(instance))
    }
}

/// A round that stands.
struct Past {
    round: Round,
    /// it was made with the reading under binders
    second: bool,
    /// the line's body, or the function of ↔ steps
    evidence: Tm,
    steps: Vec<Step>,
    /// of ↔ steps: the way to each place, with the number of the place around it
    ways: Vec<(Way, usize)>,
    /// for each of the tests in [`runs_on`]
    runs: [RefCell<Runs>; 3],
}

/// What is known of the runs that reach a round.
#[derive(Default)]
struct Runs {
    looked_at: Set<Run>,
    /// for each step of those, how many rounds in a row lead to it, its own included
    long: Map<usize, usize>,
    /// the steps that were looked at last, with their spots
    spots: Option<(Vec<usize>, Rc<Spots>)>,
}

/// What one rewriting remembers of its last rounds.
#[derive(Clone, Default)]
pub struct Watch {
    last: VecDeque<Rc<Past>>,
    /// of each kind of round, the last ones
    runs: Map<Round, VecDeque<Rc<Past>>>,
}

impl Watch {
    /// After a round that stands, over a type of `cx`. `evidence`: the body of its line, under the dimension, or its function.
    pub fn after(
        &mut self,
        tc: &mut Tc,
        rules: &mut Rules,
        (cx, round): (Cx, Round),
        evidence: Tm,
        (fired, ways): (&[Fired], Vec<(Way, usize)>),
    ) -> Option<Endless> {
        let step = |it: &Fired| Step {
            equation: it.equation,
            at: it.at,
            proof: it.by.proof,
            put: it.put,
            end: it.end,
            way: it.way,
            around: it.around,
        };
        let steps = fired.iter().map(step).collect();
        let now = Rc::new(Past {
            round,
            second: rules.rounds.second,
            evidence,
            steps,
            ways,
            runs: Default::default(),
        });
        let run = self.runs.entry(round).or_default();
        for (all, most) in [(&mut self.last, 2 * RING), (&mut *run, NESTED)] {
            all.push_back(now.clone());
            if all.len() > most {
                all.pop_front();
            }
        }
        tc.m.meter.walk(fired.len() as u64);
        let run = run.make_contiguous();
        ring(tc, rules, self.last.make_contiguous()).or_else(|| runs_on(tc, rules, cx, run))
    }
}

/// The last `2n` rounds are `n` rounds made twice.
fn ring(tc: &mut Tc, rules: &mut Rules, last: &[Rc<Past>]) -> Option<Endless> {
    let mut twice = |&n: &usize| {
        let (first, second) = last[last.len() - 2 * n..].split_at(n);
        let mut pairs = first.iter().zip(second);
        let alike = |(a, b): (&Rc<Past>, &Rc<Past>)| (a.round, a.evidence) == (b.round, b.evidence);
        // (a line does not show how its places were written)
        let mut written =
            |it: &Step| (rules.kept.written).of(tc, it.at.cx, (it.at.v, it.at.ty), How::Letter);
        pairs.clone().all(alike)
            && pairs
                .all(|(a, b)| (a.steps.iter().zip(&b.steps)).all(|(a, b)| written(a) == written(b)))
    };
    let n = (1..=last.len() / 2).find(|n| twice(n))?;
    let steps = last[last.len() - n..].iter().flat_map(|it| &it.steps);
    let (kind, by) = (Kind::Ring, once(steps.map(|it| it.equation)));
    Some(Endless { kind, by })
}

/// An equation has been applied to its own result in the last rounds of one kind.
fn runs_on(tc: &mut Tc, rules: &mut Rules, cx: Cx, run: &[Rc<Past>]) -> Option<Endless> {
    let tests = [
        (Kind::PutsBack(PUT_BACK), PUT_BACK),
        (Kind::Nests, NESTED),
        (Kind::PutsBack(NESTED), NESTED),
    ];
    for (test, (kind, rounds)) in tests.into_iter().enumerate() {
        let (last, nests) = (&run[run.len().checked_sub(rounds)?..], kind == Kind::Nests);
        let newest = &last[rounds - 1];
        let due = nests || last.iter().any(|it| it.second) == (rounds == NESTED);
        // those that each of the rounds has
        let steps = newest.steps.iter().filter(|_| due);
        let mut keys = Set::from_iter(steps.map(|it| it.key(nests)));
        for earlier in last[..rounds - 1].iter().rev() {
            let steps = earlier.steps.iter().filter(|_| !keys.is_empty());
            let made = Set::from_iter(steps.map(|it| it.key(nests)));
            keys.retain(|it| made.contains(it));
        }
        for it in newest.steps.iter().filter(|_| nests) {
            if keys.contains(&it.key(nests)) && !rules.nests(tc, cx, it.equation) {
                keys.remove(&it.key(nests));
            }
        }
        if keys.is_empty() {
            continue;
        }
        let reached = counted(tc, (cx, &mut rules.kept.written), last, &keys, (test, kind));
        let long = &newest.runs[test].borrow().long;
        let ended = |&k: &usize| long[&k] >= rounds;
        if let Some(k) = reached.into_iter().find(ended) {
            let by = vec![newest.steps[k].equation];
            return Some(Endless { kind, by });
        }
    }
    None
}

/// Notes the runs of these keys in the rounds that lack them. Gives the steps of the last round that carry a run on, from the left.
fn counted(
    tc: &mut Tc,
    (cx, written): (Cx, &mut Written),
    last: &[Rc<Past>],
    keys: &Set<Run>,
    (test, kind): (usize, Kind),
) -> Vec<usize> {
    let (nests, climbs) = (kind == Kind::Nests, kind != Kind::PutsBack(NESTED));
    let runs = |k: usize| &last[k].runs[test];
    let known = |&k: &usize| !keys.any(|it| !runs(k).borrow().looked_at.contains(it));
    let first = (0..last.len() - 1).rev().find(known).unwrap_or(0);
    let (mut before, mut reached) = (None::<(Vec<usize>, Rc<Spots>)>, Vec::new());
    for (k, new) in last.iter().enumerate().skip(first) {
        let concerned = |&j: &usize| keys.contains(&new.steps[j].key(nests));
        let wanted = Vec::from_iter((0..new.steps.len()).filter(concerned));
        let kept = (runs(k).borrow_mut().spots.take()).filter(|it| it.0 == wanted);
        let spots = kept.map_or_else(
            || Spots::of(tc, cx, new, (&wanted, climbs)).into(),
            |it| it.1,
        );
        let mut here = runs(k).borrow_mut();
        for &j in &wanted {
            here.looked_at.insert(new.steps[j].key(nests));
            here.long.entry(j).or_insert(1);
        }
        if let Some((were, was)) = before {
            let (old, long) = (&*last[k - 1], &runs(k - 1).borrow().long);
            let like = |i: usize, j: usize| old.steps[i].key(nests) == new.steps[j].key(nests);
            let pairs = match new.round {
                Round::Iff => {
                    let at = |&i: &usize| ((old.steps[i].way, old.steps[i].key(nests)), i);
                    let stood = Map::from_iter(were.iter().map(at));
                    let mut found = Vec::new();
                    for &j in &wanted {
                        let (it, place) = (&new.steps[j], |k: usize| new.ways.get(k));
                        let around = std::iter::successors(place(it.around), |it| place(it.1));
                        for way in around.map(|it| it.0).chain(nests.then_some(it.way)) {
                            tc.m.meter.walk(1);
                            found.extend(stood.get(&(way, it.key(nests))).map(|&i| (i, j)));
                        }
                    }
                    found
                }
                _ => {
                    let both = [(old, &*was), (&**new, &*spots)];
                    beneath(tc, both, nests.then_some(&mut *written), &like)
                }
            };
            reached.clear();
            for (i, j) in pairs {
                let most = here.long[&j].max(long[&i] + 1);
                here.long.insert(j, most);
                reached.push(j);
            }
        }
        here.spots = Some((wanted.clone(), spots.clone()));
        before = Some((wanted, spots));
    }
    reached
}

/// A part of a line's body, with the number of variables bound over it.
type At = (Tm, u32);

/// The parts of a line's body that are a place, or an elimination that waits on one.
#[derive(Default)]
struct Spots {
    /// with the steps there
    at: Map<At, Vec<usize>>,
    /// of each part that names the dimension, the longest way down through such parts
    high: Map<At, u32>,
    /// a place counts as the elimination that waits on it
    climbs: bool,
}

impl Spots {
    fn of(tc: &mut Tc, cx: Cx, round: &Past, (wanted, climbs): (&[usize], bool)) -> Spots {
        let mut look = Look {
            cx,
            round,
            wanted,
            puts: Map::default(),
            found: Spots {
                climbs,
                ..Spots::default()
            },
        };
        if round.round != Round::Iff {
            look.at(tc, (round.evidence, 0));
        }
        look.found
    }

    fn at(&self, it: At) -> &[usize] {
        self.at.get(&it).map_or(&[], |it| it)
    }

    /// Whether `t` eliminates its part `kid`, and stands for it. A call that is written waits on nothing.
    fn waits(&self, tc: &Tc, t: Tm, kid: Tm) -> bool {
        let terms = tc.m.terms;
        let (head, args) = terms.applied(t);
        let on = |(_, indices, _): (_, usize, _)| args.get(indices) == Some(&kid);
        self.climbs
            && (terms.eliminated(t) == Some(kid)
                || matches!(terms.node(t), Node::The(_, it) if it == kid)
                || terms.cases(head).is_some_and(on))
    }
}

struct Look<'x> {
    cx: Cx,
    round: &'x Past,
    wanted: &'x [usize],
    /// for each number of binders, the terms that were put, as they are written there
    puts: Map<u32, Map<Tm, usize>>,
    found: Spots,
}

impl Look<'_> {
    fn put(&mut self, tc: &mut Tc, (t, under): At) -> Option<usize> {
        let depth = self.cx.depth + 1 + under;
        let there = self.puts.entry(under).or_insert_with(|| {
            let mut all = Map::default();
            for &k in self.wanted.iter().rev() {
                let it = &self.round.steps[k];
                if let Some(more) = depth.checked_sub(it.at.cx.depth) {
                    all.insert(tc.m.shift(it.put, more), k);
                }
            }
            all
        });
        there.get(&t).copied()
    }

    fn at(&mut self, tc: &mut Tc, it @ (t, under): At) {
        if !may_name(tc.m, t, under) || self.found.high.contains_key(&it) {
            return;
        }
        tc.m.deeper();
        let (put, mut high) = (self.put(tc, it), 0);
        let mut here = Vec::from_iter(put);
        for (kid, more) in Vec::from_iter(tc.m.terms.kids(t).filter(|_| put.is_none())) {
            let below = (kid, under + more);
            self.at(tc, below);
            high = high.max(self.found.high.get(&below).map_or(0, |it| it + 1));
            if self.found.waits(tc, t, kid) {
                here.extend(self.found.at(below));
            }
        }
        self.found.high.insert(it, high);
        if !here.is_empty() {
            self.found.at.insert(it, here);
        }
    }
}

/// The pairs of an old step and a new one, from the left, that `follows` takes, and of which the new stands beneath the old; with
/// `or_at`, also where it stood ([`Step::leads_to`]). A step stands at the outermost elimination that waits on its place.
fn beneath(
    tc: &mut Tc,
    [(old, was), (new, is)]: [(&Past, &Spots); 2],
    mut or_at: Option<&mut Written>,
    follows: &dyn Fn(usize, usize) -> bool,
) -> Vec<(usize, usize)> {
    let (mut found, mut seen, mut inside) = (Vec::new(), Set::default(), Set::default());
    // with each pair of parts: whether the old one is waited on
    let mut todo = vec![(old.evidence, new.evidence, 0, false)];
    while let Some(both @ (u, v, under, waited)) = todo.pop() {
        let top = (v, under);
        let Some(&high) = is.high.get(&top) else {
            continue;
        };
        if !(was.high.contains_key(&(u, under)) && seen.insert(both)) {
            continue;
        }
        tc.m.meter.walk(1);
        let stood = was.at((u, under)).iter();
        for &j in stood.filter(|_| !waited) {
            for &k in is.at(top).iter().filter(|&&k| follows(j, k)) {
                let leads = |written| old.steps[j].leads_to(tc, written, &new.steps[k]);
                found.extend(or_at.as_deref_mut().is_some_and(leads).then_some((j, k)));
            }
            let mut below = Vec::from_iter((high > 0).then_some((top, false)));
            while let Some((it @ (t, deep), stands)) = below.pop() {
                if !(is.high.contains_key(&it) && inside.insert((j, it, stands))) {
                    continue;
                }
                tc.m.meter.walk(1);
                let there = is.at(it).iter().filter(|&&k| stands && follows(j, k));
                found.extend(there.map(|&k| (j, k)));
                let kid = |(kid, more)| ((kid, deep + more), !is.waits(tc, t, kid));
                below.extend(
                    Vec::from_iter(tc.m.terms.kids(t).map(kid))
                        .into_iter()
                        .rev(),
                );
            }
        }
        // (the way goes on through nodes of one form; applications are lined up from the last argument)
        let applied = tc.m.terms.app(u).is_some() && tc.m.terms.app(v).is_some();
        if applied || same_node(tc, u, v) {
            let [a, b] = [u, v].map(|t| Vec::from_iter(tc.m.terms.kids(t)));
            let lined_up = a.len().min(b.len()) - usize::from(a.len() != b.len());
            let kids = (a.into_iter().rev().zip(b.into_iter().rev())).take(lined_up);
            todo.extend(kids.map(|(a, b)| (a.0, b.0, under + a.1, was.waits(tc, u, a.0))));
        }
    }
    found
}

impl Rules {
    /// Whether equation `n` fits its own result at any instance: its side shows every argument, and its other side holds an instance of it.
    pub fn nests(&mut self, tc: &mut Tc, cx: Cx, n: usize) -> bool {
        let (all, applied) = (self.has.equations.clone(), self.rounds.on.parts);
        let it = &all[n];
        *it.known.nests[usize::from(applied)].get_or_init(|| {
            it.gives != Gives::Proof
                && !super::apply::permutes(tc, it)
                && holds_its_side(tc, cx, it, applied) == Some(true)
        })
    }
}

/// `applied`: functions are taken at arguments, as they are where function parts are places.
fn holds_its_side(tc: &mut Tc, mut cx: Cx, it: &Equation, applied: bool) -> Option<bool> {
    let (mut vars, mut bound) = (it.of.open.clone(), Vec::new());
    for var in &vars {
        let (ty, x);
        ty = tc.written_in(cx, var.ty, &vars, &bound, &[])?;
        (cx, x) = tc.m.assume(cx, ty);
        bound.push((var.key, x));
    }
    let [from, to] = [it.from, it.to].map(|side| tc.written_in(cx, side, &vars, &bound, &[]));
    let (mut to, mut shown) = (to?, Binds::default());
    let both = (it.from, from?);
    let fits = tc.instance(cx, it.of.vars(false), both, &mut shown);
    if fits && shown.unread {
        tc.read_on(cx, it.of.vars(false), both, &mut shown);
    }
    if !fits || vars.iter().any(|var| shown.of(var.key).is_none()) {
        return Some(false);
    }
    let (mut sides, mut ty) = (vec![it.from], it.ty);
    while let Some((dom, pi)) = ty.some().filter(|_| applied).and_then(|ty| tc.term_pi(ty)) {
        let (there, y);
        there = tc.written_in(cx, dom, &vars, &bound, &[])?;
        (cx, y) = tc.m.assume(cx, there);
        let (level, x) = tc.rigid(dom);
        let key = Key::Rigid(level);
        vars.push(Var {
            key,
            own: 0,
            ty: dom,
        });
        bound.push((key, y));
        sides.push(tc.m.app(sides[sides.len() - 1], x));
        (to, ty) = (tc.m.app(to, y), tc.m.pi_cod(pi, x));
    }
    let vars = Vars::new(&vars, it.of.vars(false).levels, false);
    Some((sides.into_iter()).any(|side| tc.holds_an_instance(cx, vars, side, to)))
}
