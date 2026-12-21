// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Paths. A congruence is its term over the paths of its parts at one dimension. A step is added to a path by a coercion, at
//! either end.

use super::cases::binders;
use super::{Slot, Typed, Writer, untold};
use crate::grind::proof::{Of, P, Pf};
use crate::grind::terms::{Code, Head, N};
use crate::grind::{Search, Try};
use crate::omega::kit::K;
use antt_values::data::ConInfo;
use antt_values::{Kind, Map, Node, Ren, Set, Tm, Val, View};
use std::collections::BTreeMap;

/// At which end of the interval a path, as it is written most cheaply, begins.
#[derive(Clone, Copy, PartialEq)]
enum Way {
    /// its ends convert
    Stays,
    Forth,
    Back,
}

/// A path, and whether it is taken backward.
type Step = (P, bool);

/// The variables that stand in a value for parts that are written by themselves, each with that term; and for each part that moves,
/// its start, its variable and its end.
#[derive(Default)]
struct Holes {
    all: Vec<(Val, Tm)>,
    moved: Vec<(N, Val, N)>,
    /// the whole is taken backward
    back: bool,
}

impl Writer<'_, '_, '_, '_> {
    pub(super) fn is(&self, p: P) -> Pf {
        (self.parted.get(&p)).map_or_else(|| self.s.proofs.row(p).is.clone(), Pf::clone)
    }

    /// Part `k` makes one call with the term, and is written with it so that the two are read back as the call.
    fn goes_with(&self, of: N, k: usize) -> bool {
        match (self.s.head(of), self.s.head(self.s.kid(of, k))) {
            (Head::App, Head::App | Head::Elim(_)) => k == 0,
            (_, head) => matches!(head, Head::Code(Code::Cases, _)),
        }
    }

    /// Notes the congruence anew, so that the path of a part that `goes_with` it is written out with it: as one congruence, or else
    /// step by step.
    pub(super) fn part_out(&mut self, p: P) {
        self.s.probe();
        let Pf::Along(n, all, to) = self.is(p) else {
            return;
        };
        let mut all = all.to_vec();
        // (a path between parts of no known type cannot stand by itself)
        for (k, path) in &mut all {
            let part = self.s.kid(n, *k as usize);
            if !self.goes_with(n, *k as usize) && self.s.type_of(part) == Val::NONE {
                let steps = self.laid_out(*path);
                *path = self.as_one_congruence(&steps, *path).unwrap_or(*path);
            }
        }
        let Some(at) = all.iter().position(|it| self.goes_with(n, it.0 as usize)) else {
            self.parted.insert(p, Pf::Along(n, all.into(), to));
            return;
        };
        let (k, path) = all[at];
        let steps = self.laid_out(path);
        let steps = (self.as_one_congruence(&steps, path)).map_or(steps, |it| self.laid_out(it));
        let Some((&last, front)) = steps.split_last() else {
            all.remove(at);
            self.parted.insert(p, Pf::Along(n, all.into(), to));
            return;
        };
        let (mut each, mut from, ty) = (Vec::new(), n, self.s.type_of(n));
        for &step in front {
            let mut parts = Vec::from_iter(self.s.kids(n).iter().map(|&it| self.s.shown(it)));
            parts[k as usize] = self.s.shown(self.s.ends_of(step).1);
            let next = self.s.rebuilt(n, &parts);
            let next = self.s.read(next, ty);
            let line = Pf::Along(n, [(k, step)].into(), next);
            each.push(self.s.pf(line, Of::Path(from, next)));
            from = next;
        }
        all[at].1 = last;
        let mut whole = Pf::Along(n, all.into(), to);
        if !each.is_empty() {
            each.push(self.s.pf(whole, Of::Path(from, to)));
            (each.iter()).for_each(|&it| _ = self.parted.insert(it, self.is(it)));
            whole = Pf::Trans(each.into());
        }
        self.parted.insert(p, whole);
    }

    /// The steps of the path that move. Its congruences are written out wherever they stand.
    fn laid_out(&mut self, path: P) -> Vec<P> {
        let (mut todo, mut steps) = (vec![(path, false)], Vec::new());
        while let Some((p, back)) = todo.pop() {
            self.s.toil(1);
            if !self.parted.contains_key(&p) {
                self.part_out(p);
            }
            match self.is(p) {
                Pf::Trans(all) if back => todo.extend(all.iter().map(|&q| (q, back))),
                Pf::Trans(all) => todo.extend(all.iter().rev().map(|&q| (q, back))),
                Pf::Sym(q) => todo.push((q, !back)),
                Pf::At(q, ..) if matches!(self.is(q), Pf::Trans(_) | Pf::Sym(_) | Pf::At(..)) => {
                    todo.push((q, back))
                }
                Pf::Refl(_) => {}
                Pf::Along(_, all, _) if all.is_empty() => {}
                is => {
                    let line = if let Pf::At(q, ..) = is { q } else { p };
                    (self.always).extend(matches!(self.is(line), Pf::Along(..)).then_some(line));
                    steps.push(if back { self.s.sym(p) } else { p });
                }
            }
        }
        steps
    }

    fn as_one_congruence(&mut self, steps: &[P], path: P) -> Option<P> {
        let (mut first, mut at, mut parts) = (None, None, BTreeMap::<_, Vec<_>>::new());
        for &step in steps {
            let (p, back) = if let Pf::Sym(q) = self.is(step) {
                (q, true)
            } else {
                (step, false)
            };
            let Pf::Along(a, all, b) = self.is(p) else {
                return None;
            };
            let (start, end) = if back { (b, a) } else { (a, b) };
            // (a conversion may have stood between two steps)
            (at.replace(end).is_none_or(|it| it == start)).then_some(())?;
            let first = *first.get_or_insert(start);
            let form = |n| (self.s.head(n), self.s.kids(n).len());
            let lands = |&(k, q): &(u32, P)| self.s.ends_of(q).1 == self.s.kid(b, k as usize);
            (form(a) == form(first) && form(b) == form(a) && all.iter().all(lands)).then_some(())?;
            for &(k, q) in all.iter() {
                (parts.entry(k).or_default()).push(if back { self.s.sym(q) } else { q });
            }
        }
        let (first, last) = (first?, self.s.ends_of(path).1);
        let all = Vec::from_iter(parts.into_iter().map(|(k, all)| (k, self.s.trans(&all))));
        let it = (self.s).pf(Pf::Along(first, all.into(), last), Of::Path(first, last));
        self.always.insert(it);
        Some(it)
    }

    /// The row is written out in place. One that something else names too is written once, and applied.
    fn opens(&self, p: P, own: P) -> bool {
        p == own || self.uses.get(&p).is_none_or(|&n| n == 1) || self.always.contains(&p)
    }

    fn way(&mut self, (p, back): Step, own: P) -> Way {
        self.s.probe();
        self.s.toil(1);
        match self.is(p) {
            Pf::Refl(_) => Way::Stays,
            Pf::At(q, ..) => self.way((q, back), own),
            Pf::Sym(q) => self.way((q, !back), own),
            Pf::Along(_, all, _) if all.is_empty() => Way::Stays,
            Pf::Along(_, all, _) if self.opens(p, own) => {
                let all = Vec::from_iter(all.iter().map(|it| self.way((it.1, back), own)));
                let first = match back {
                    true => [Way::Back, Way::Forth],
                    false => [Way::Forth, Way::Back],
                };
                (first.into_iter().find(|it| all.contains(it))).unwrap_or(Way::Stays)
            }
            Pf::Field(q, _) if self.opens(p, own) => self.way((q, back), own),
            _ if back => Way::Back,
            _ => Way::Forth,
        }
    }

    /// The path at the dimension `j`, so that its start is at 0; with `back`, its end.
    fn at(&mut self, (p, back): Step, j: Tm, own: P) -> Try<Tm> {
        self.s.probe();
        match self.is(p) {
            Pf::Refl(n) => self.term(n),
            Pf::At(q, ..) if matches!(self.s.proofs.row(q).of, Of::Path(..)) => {
                self.at((q, back), j, own)
            }
            Pf::Sym(q) => self.at((q, !back), j, own),
            Pf::Along(n, all, _) if all.is_empty() => self.term(n),
            Pf::Along(..) if self.opens(p, own) => {
                let mut holes = Holes {
                    back,
                    ..Default::default()
                };
                let v = self.line((p, back), j, own, &mut holes)?;
                self.with_holes(v, &holes)
            }
            Pf::Field(q, k) if self.opens(p, own) => {
                let whole = self.at((q, back), j, own)?;
                self.field(self.s.ends_of(q), whole, k as usize)
            }
            Pf::Line(body, depth, named, paths) if self.opens(p, own) && !back => {
                let mut with = vec![j; (depth - self.base) as usize];
                for &x in named.iter() {
                    with[(self.s.proofs.var(x).level - self.base) as usize] = self.variable(x)?;
                }
                let mut holes = Holes::default();
                for &q in paths.iter() {
                    let t = self.stated_row(q)?;
                    with.push(self.a_slot(Slot::For(t), Default::default()));
                    if let Of::Path(a, b) = self.s.proofs.row(q).of {
                        let at = self.applied_at((q, false), j)?;
                        let x = self.hole(a, at, &mut holes);
                        holes.moved.push((a, x, b));
                    }
                }
                with.push(j);
                let t = self.loosened(body, &with);
                let call =
                    (self.shows_cases(t)).then(|| self.as_a_call(self.s.ends_of(p), &holes.moved));
                (call.flatten()).map_or(Ok(t), |v| self.with_holes(v, &holes))
            }
            _ => self.applied_at((p, back), j),
        }
    }

    fn applied_at(&mut self, (p, back): Step, j: Tm) -> Try<Tm> {
        let p = if back { self.s.sym(p) } else { p };
        let (row, t) = (self.row(p)?, self.stated_row(p)?);
        self.applied.insert(row);
        Ok(self.mk(Node::ExtApp(t, &[j])))
    }

    /// [`Writer::at`] as a value, with a variable in place of each part that is written by itself.
    fn line(&mut self, (p, back): Step, j: Tm, own: P, holes: &mut Holes) -> Try<Val> {
        self.s.probe();
        match self.is(p) {
            Pf::At(q, ..) if matches!(self.is(q), Pf::Along(..)) => {
                self.line((q, back), j, own, holes)
            }
            Pf::Along(n, all, to) if !all.is_empty() && self.opens(p, own) => {
                let (mut parts, before) = (Vec::new(), holes.moved.len());
                for k in 0..self.s.kids(n).len() {
                    parts.push(match all.iter().find(|it| it.0 as usize == k) {
                        Some(it) => self.line((it.1, back), j, own, holes)?,
                        None => self.part(n, k, holes)?,
                    });
                }
                let v = self.s.rebuilt(n, &parts);
                let moved =
                    Vec::from_iter(holes.moved[before..].iter().map(|&(a, x, b)| {
                        match back == holes.back {
                            true => (a, x, b),
                            false => (b, x, a),
                        }
                    }));
                // (a part that stays has a variable too, so the value does not tell which parts move)
                let key = (v, to, moved);
                if let Some(&known) = self.lines.get(&key) {
                    return Ok(known);
                }
                // (a record with a private field is written by the call that made it, if one is known)
                let shut = matches!(self.s.head(n), Head::Rec(_)) && {
                    let ty = self.s.type_head(n);
                    self.s.has_a_private_field(ty)
                };
                let long = (shut || self.waits_on_long_cases(n)) && self.s.ends_of(p).0 == n;
                let call = long.then(|| self.as_a_call((n, to), &key.2)).flatten();
                Ok(*self.lines.entry(key).or_insert(call.unwrap_or(v)))
            }
            Pf::Sym(q) => self.line((q, !back), j, own, holes),
            _ => {
                let ((a, b), t) = (self.s.ends_of(p), self.at((p, back), j, own)?);
                let (n, end) = if back == holes.back { (a, b) } else { (b, a) };
                if let Head::Code(Code::Cases, _) = self.s.head(n) {
                    return Err(untold());
                }
                let t = self.stated(t, Typed::Term(n))?;
                let x = self.hole(n, t, holes);
                holes.moved.push((n, x, end));
                Ok(x)
            }
        }
    }

    /// It is a long match, written out.
    pub(super) fn shows_cases(&self, mut t: Tm) -> bool {
        let terms = self.s.tc.m.terms;
        let long = terms.weight(t) >= 24;
        while let Some(inner) = terms.eliminated(t) {
            t = inner;
        }
        long && matches!(terms.node(t), Node::Elim(..))
    }

    /// The calls that have computed to the term, and the next few to which they unfold, as far as they name no more than the term does.
    pub(super) fn calls_of(&mut self, n: N) -> Vec<Val> {
        let (mut all, own) = (Vec::new(), self.s.shown(n));
        for mut call in self.s.terms.calls.get(&n).cloned().unwrap_or_default() {
            for _ in 0..4 {
                if self.s.tc.m.kind_of(call) != Some(Kind::Call) || all.contains(&call) {
                    break;
                } else if self.s.names_no_more_than(call, own) {
                    all.push(call);
                }
                call = self.s.tc.unfolding(call);
            }
        }
        all
    }

    fn waits_on_long_cases(&self, mut n: N) -> bool {
        while let Head::App | Head::Proj(_) = self.s.head(n) {
            n = self.s.kid(n, 0);
        }
        let long =
            |n| matches!(self.s.head(n), Head::Code(_, t) if self.s.tc.m.terms.weight(t) >= 24);
        matches!(self.s.head(n), Head::Elim(_)) && long(self.s.kid(n, 1))
    }

    /// The line as a call that has computed to the term at which it begins, if the parts that move stand in the call's arguments.
    /// Not under `Means::careful`.
    fn as_a_call(&mut self, (from, to): (N, N), moved: &[(N, Val, N)]) -> Option<Val> {
        (!self.s.how.means.careful).then_some(())?;
        self.calls_of(from).into_iter().find_map(|call| {
            let [line, end] = self.moved_in(call, Err(Val::NONE), moved, &mut Map::default())?;
            let ty = self.s.type_of(from);
            let depth = self.depth() as usize;
            let there = self.s.shown(to);
            let lands = self.s.read(end, ty) == to
                || (self.s.tc).a_look(2_000, |tc| tc.m.conv(depth, ty, end, there)) == Some(true);
            lands.then_some(line)
        })
    }

    /// The value as it is spelled, with the variables of the parts that move, and with their ends. None if no part moves, or if a type
    /// depends on one. `is`: its term, or else its type.
    fn moved_in(
        &mut self,
        v: Val,
        is: Result<N, Val>,
        moved: &[(N, Val, N)],
        done: &mut Map<Val, Option<[Val; 2]>>,
    ) -> Option<[Val; 2]> {
        self.s.probe();
        let found = |s: &Search, n| {
            moved
                .iter()
                .find(|it| it.0 == n)
                .map(|it| [it.1, s.shown(it.2)])
        };
        let known = (is.ok().or(self.s.terms.read.get(&v).copied())).and_then(|n| found(self.s, n));
        if let Some(known) = known.map(Some).or(done.get(&v).copied()) {
            return known;
        }
        // (a term may be shown as a call that names it)
        done.insert(v, None);
        self.s.toil(1);
        if is.is_ok_and(|n| matches!(self.s.head(n), Head::Unread(_))) {
            return None;
        }
        let open = self.s.tc.m.open(v);
        let it = match self.s.view(open) {
            View::Call(d, lv, args) => {
                let (mut text, (f, _), mut new) = (
                    self.s.tc.m.type_text(d),
                    self.s.tc.m.function(open),
                    Vec::new(),
                );
                for (k, x) in args.iter().enumerate() {
                    let Node::Pi(_, cod) = self.node(text) else {
                        return None;
                    };
                    text = cod;
                    let of = self.s.tc.m.along(f, args.to(k), true);
                    let free = !self.s.tc.m.terms.mentions(cod, 0, 1);
                    new.push(
                        free.then(|| self.moved_in(x, Err(of), moved, done))
                            .flatten(),
                    );
                }
                let each = |end: usize| {
                    Vec::from_iter(
                        (new.iter().zip(args.iter())).map(|(it, x)| it.map_or(x, |it| it[end])),
                    )
                };
                (new.iter().any(Option::is_some))
                    .then(|| [0, 1].map(|end| self.s.tc.m.call_value(d, lv, &each(end))))
            }
            View::Proj(r, label) if open.waits() && self.s.tc.m.type_of(open).flags() == 0 => {
                (self.moved_in(r, Err(Val::NONE), moved, done))
                    .map(|it| it.map(|r| self.s.tc.m.proj(r, label)))
            }
            _ => {
                let n = is.unwrap_or_else(|ty| self.s.read(v, ty));
                let kids = self.s.kids(n).to_vec();
                let each = |&it| self.moved_in(self.s.shown(it), Ok(it), moved, done);
                let new = Vec::from_iter(kids.iter().map(each));
                let plain = (new.iter().enumerate())
                    .all(|(k, it)| it.is_none() || !self.s.is_leaned_on(n, k));
                found(self.s, n).or((plain && new.iter().any(Option::is_some)).then(|| {
                    [0, 1].map(|end| {
                        let each = |(it, &old): (&Option<[Val; 2]>, _)| {
                            it.map_or(self.s.shown(old), |it| it[end])
                        };
                        let parts = Vec::from_iter(new.iter().zip(&kids).map(each));
                        self.s.rebuilt(n, &parts)
                    })
                }))
            }
        };
        done.insert(v, it);
        it
    }

    fn hole(&mut self, like: N, t: Tm, holes: &mut Holes) -> Val {
        let (s, place) = (&mut *self.s, (like, holes.all.len()));
        let x = *self.holes.entry(place).or_insert_with(|| {
            let ty = s.type_of(like);
            s.tc.rigid(ty).1
        });
        holes.all.push((x, t));
        x
    }

    /// A part that stays.
    fn part(&mut self, of: N, k: usize, holes: &mut Holes) -> Try<Val> {
        self.s.probe();
        let n = self.s.kid(of, k);
        let a_type = k >= self.s.fields(of).len();
        // (a code keeps its own text only if the parts that it writes out stay as they are)
        let light = matches!(self.s.head(of), Head::Code(..))
            && ((self.s.fields(n).iter()).all(|&it| self.s.node(it).height < 3)
                || self.s.type_of(n) == Val::NONE);
        if self.s.kids(n).is_empty() || a_type || light && !self.goes_with(of, k) {
            return Ok(self.shortest(n));
        } else if self.goes_with(of, k) {
            let parts = (0..self.s.kids(n).len()).map(|k| self.part(n, k, holes));
            let parts = parts.collect::<Try<Vec<_>>>()?;
            return Ok(self.s.rebuilt(n, &parts));
        } else if self.s.type_of(n) == Val::NONE {
            return Ok(self.s.shown(n));
        }
        let t = self.term(n)?;
        let t = match (self.s.head(of), k) {
            (Head::App | Head::Proj(_), 0) | (Head::Code(..), _) => self.stated(t, Typed::Term(n)),
            _ => Ok(t),
        };
        Ok(t.map_or(self.s.shown(n), |t| self.hole(n, t, holes)))
    }

    fn binds_over_a_variable(&mut self, t: Tm) -> bool {
        let (mut todo, mut seen, terms) = (vec![t], Set::default(), self.s.tc.m.terms);
        while let Some(t) = todo.pop() {
            self.s.toil(1);
            if terms.kids(t).any(|(c, n)| n > 0 && terms.loose(c) > n) {
                return true;
            }
            todo.extend(
                terms
                    .children(t)
                    .iter()
                    .filter(|&&c| terms.loose(c) > 0 && seen.insert(c)),
            );
        }
        false
    }

    fn with_holes(&mut self, v: Val, holes: &Holes) -> Try<Tm> {
        let (mut all, mut src) = (holes.all.clone(), self.base);
        for x in self.s.bound_in(v) {
            src = src.max(self.s.proofs.var(x).level + 1);
            all.push((self.s.proofs.var(x).val, self.variable(x)?));
        }
        let (call, m, key) = (self.s.call.cx, &mut *self.s.tc.m, (v, all.len()));
        if !self.texts_of_lines.contains_key(&key) {
            let (dst, stamp) = (call.depth + all.len() as u32, m.stamp());
            let mut by = Ren {
                src,
                dst,
                stamp,
                ..Ren::own(call)
            };
            (all.iter().zip(call.depth..)).for_each(|(it, to)| _ = m.send(&mut by, it.0, to));
            let t = m.read_back(&by, v, src).map_err(|_| untold())?;
            let t = self.unrooted(t);
            let binds = self.binds_over_a_variable(t);
            let slots = Vec::from_iter(all.iter().skip(holes.all.len()).map(|it| it.1));
            let alone = self.loosened(t, &[vec![self.often[4]; holes.all.len()], slots].concat());
            self.stands_in_a_value(alone);
            self.texts_of_lines.insert(key, (t, binds));
        }
        let (t, binds) = self.texts_of_lines[&key];
        // (a slot stands for a term that does not tell its type, or that would move under a binder of the text, as no loose term can)
        let one = |(k, it): (usize, &(Val, Tm))| match (binds || !self.infers(it.1))
            && k < holes.all.len()
        {
            true => self.a_slot(Slot::For(it.1), Default::default()),
            false => it.1,
        };
        let with = Vec::from_iter(all.iter().enumerate().map(one));
        let t = self.loosened(t, &with);
        Ok(t)
    }

    /// Field `k` of `whole`, which is of the form and type of these two.
    fn field(&mut self, (a, b): (N, N), whole: Tm, k: usize) -> Try<Tm> {
        if let Node::Rec(_, all) | Node::Con(_, all) = self.node(self.bare(whole)) {
            return all.get(k).copied().ok_or_else(untold);
        }
        let shows = |n| matches!(self.s.head(n), Head::Rec(_) | Head::Con(_) | Head::Suc);
        let like = if shows(a) { a } else { b };
        match self.s.head(like) {
            Head::Rec(labels) => {
                let label = self.s.tc.m.terms.labels(labels)[k];
                let whole = self.stated(whole, Typed::Term(like))?;
                Ok(self.mk(Node::Proj(whole, label)))
            }
            Head::Con(c) => {
                let (own, ty) = (self.s.fields(like)[k], self.s.type_head(like));
                if !self.s.tc.builds(c, ty) {
                    return Err(untold());
                }
                let at = self.s.tc.m.con_ref(c).at;
                let of = self.s.tc.m.entry_type(ty, at, k, |_, _| Val::STAR);
                let level = self.level_of(of)?;
                let of = self.value(of, Val::NONE)?;
                let other = self.term(own)?;
                // (a function of what the other constructors give)
                let case = |w: &mut Writer, d, info: &ConInfo| {
                    let all = binders(&info.recs);
                    let x = if d == at {
                        all - binders(&info.recs[..k])
                    } else {
                        0
                    };
                    let x = w.s.tc.m.out().var(x);
                    Some(w.s.tc.m.out().lams(all + 1, x))
                };
                let into = self.arrow(of, of);
                let field = self.by_cases((ty, whole), (into, level), (at, k + 1), &case)?;
                Ok(self.app(field, &[other]))
            }
            Head::Suc => Ok(self.s.kit.call(self.s.tc, K::Pred, &[whole])),
            _ => Err(untold()),
        }
    }

    /// The steps that move, in order. `own` is written out though others name it.
    fn steps(&mut self, all: &[P], own: P) -> Vec<(Step, Way)> {
        let mut todo = Vec::from_iter(all.iter().rev().map(|&p| (p, false)));
        let mut steps = Vec::new();
        while let Some((p, back)) = todo.pop() {
            match self.is(p) {
                Pf::Trans(all) if self.opens(p, own) && back => {
                    todo.extend(all.iter().map(|&q| (q, back)))
                }
                Pf::Trans(all) if self.opens(p, own) => {
                    todo.extend(all.iter().rev().map(|&q| (q, back)))
                }
                Pf::Sym(q) => todo.push((q, !back)),
                Pf::At(q, ..) if matches!(self.is(q), Pf::Trans(_) | Pf::Sym(_) | Pf::At(..)) => {
                    todo.push((q, back))
                }
                _ => steps.push(((p, back), self.way((p, back), own))),
            }
        }
        steps.retain(|it| it.1 != Way::Stays);
        steps
    }

    /// `it` moved along a step, or `against` it, in the family that `family` makes of the path at a dimension.
    fn across(
        &mut self,
        (step, way): (Step, Way),
        against: bool,
        own: P,
        it: Tm,
        family: &Family,
    ) -> Try<Tm> {
        let j = self.a_dimension();
        let at = self.at((step.0, step.1 != (way == Way::Back)), j, own)?;
        let family = family(self, at)?;
        let (line, [zero, one, ..]) = (self.under(Some(j), family), self.often);
        let [r, s] = match (way == Way::Back) != against {
            true => [one, zero],
            false => [zero, one],
        };
        Ok(self.mk(Node::Coe([r, s, line, it])))
    }

    /// `it` moved along the whole path.
    pub(super) fn moved(&mut self, path: P, it: Tm, family: &Family) -> Try<Tm> {
        let none = P(u32::MAX);
        (self.steps(&[path], none).into_iter())
            .try_fold(it, |it, step| self.across(step, false, none, it, family))
    }

    /// The path that goes through these in turn. It grows from the first step that need not be turned around.
    pub(super) fn chain(&mut self, all: &[P]) -> Try<Tm> {
        let (start, mut own) = (
            self.s.ends_of(all[0]).0,
            if let [p] = *all { p } else { P(u32::MAX) },
        );
        while all.len() == 1
            && let Pf::At(q, ..) | Pf::Sym(q) = self.is(own)
            && self.uses.get(&q) == self.uses.get(&own)
        {
            own = q;
        }
        let steps = self.steps(all, own);
        let first = steps.iter().position(|it| it.1 == Way::Forth);
        let seed = first.map(|k| steps[k].0);
        let whole = |w: &Self, (p, back): Step| {
            !back && !matches!(w.is(p), Pf::Along(..) | Pf::Field(..) | Pf::Line(..))
        };
        let mut path = match seed {
            Some(step) if whole(self, step) || !step.1 && !self.opens(step.0, own) => {
                self.row(step.0)?
            }
            _ => {
                let i = self.a_dimension();
                let body = seed.map_or_else(|| None, |step| Some(self.at(step, i, own)));
                let body = body.unwrap_or_else(|| self.term(start))?;
                // (a value that may have several types is not shared with another row's)
                let own = seed.is_some() || !self.infers(body);
                let body = self.under(own.then_some(i), body);
                self.mk(Node::ExtLam(body))
            }
        };
        if steps.len() == first.map_or(0, |_| 1) {
            return Ok(path);
        }
        let ty = self.type_of_ends(start, self.s.ends_of(all[all.len() - 1]).1)?;
        if let Some((p, back)) = seed.filter(|_| first > Some(0)) {
            let ends = self.s.ends_of(p);
            let end = self.term(if back { ends.0 } else { ends.1 })?;
            for &step in steps[..first.unwrap_or(0)].iter().rev() {
                path = self.across(step, true, own, path, &|w, at| Ok(w.path_type(ty, at, end)))?;
            }
        }
        let start = self.term(start)?;
        for &step in &steps[first.map_or(0, |k| k + 1)..] {
            path = self.across(step, false, own, path, &|w, at| {
                Ok(w.path_type(ty, start, at))
            })?;
        }
        Ok(path)
    }

    /// ⊥, by moving 0 along a family of types that is ℕ where the path begins and ⊥ where it ends.
    pub(super) fn apart(&mut self, path: P) -> Try<Tm> {
        let (a, b) = self.s.ends_of(path);
        let (ty, zero) = (self.s.type_head(a), self.s.tc.m.level_nat(0));
        let less = (self.s.numeral(a).cloned()).zip(self.s.numeral(b).cloned());
        let less = less.map(|(m, n)| {
            (
                m <= n,
                crate::omega::kit::Numerals::numeral(self.s.tc, &m.min(n)),
            )
        });
        let own = match (self.s.head(a), less) {
            (Head::Con(c), _) => self.s.tc.m.con_ref(c).at,
            (_, Some((zero, _))) => u32::from(!zero),
            _ => u32::from(self.s.numeral(a).is_none_or(|it| !it.is_zero())),
        };
        let (small, one) = (self.mk(Node::Type(zero)), self.s.tc.m.level_succ(zero));
        let yes = self.s.kit.nat.1;
        let no = self.s.kit.bottom.1;
        let it = self.s.tc.m.nat_node(0);
        self.moved(path, it, &|w, at| {
            let on = less.map_or(at, |it| w.s.kit.call(w.s.tc, K::Sub, &[at, it.1]));
            w.by_cases((ty, on), (small, one), (own, 0), &|w, d, info| {
                let it = if d == own { yes } else { no };
                Some(w.s.tc.m.out().lams(binders(&info.recs), it))
            })
        })
    }
}

type Family<'f> = dyn Fn(&mut Writer, Tm) -> Try<Tm> + 'f;
