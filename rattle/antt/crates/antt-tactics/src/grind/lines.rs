// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Paths between terms that are alike, where types move with the parts.
//!
//! Such a path is one term under a dimension, in which each pair of parts that differ is led along one path wherever it stands.
//! The typing rules judge it before it is used.

use super::facts::From;
use super::proof::{Of, P, Pf, V};
use super::read::quoted;
use super::terms::{Head, N};
use super::trail::kept;
use super::trail::{Flag, Once, Table, undone};
use super::{Search, Try};
use antt_values::value::OPEN;
use antt_values::{Cx, Map, Name, Node, Set, Tag, Tm, Val, View};
use std::rc::Rc;

/// How many pairs one plan may compare, and how many terms of a class may stand in for a part.
const PAIRS: usize = 400;
const STAND_INS: usize = 8;
/// The steps for writing and checking one line.
const A_CHECK: u64 = 5_000;

undone! {
    pub struct Lines {
        /// plans that were checked, by their ends and paths
        tried: Once<(N, N, bool, Vec<(N, N)>)>,
        /// for a term that computes, but maybe to another type: the form that its first part has
        moving: Table<N, N>,
        pub some_move: Flag,
        carried: Once<N>,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// whether two terms have one type
    one_type: Map<(N, N), bool>,
    /// by a term, the match or projection on which it stands, and the form for which that waits
    carried: Map<(N, N, N), Carried>,
}

/// What comes of a term once the form on which it waits is known.
#[derive(Clone)]
enum Carried {
    /// a line, as `Pf::Line` has it, and its end
    Stays(Tm, u32, Rc<[V]>, N),
    /// Its type moves; it comes to this term.
    Moves(Option<N>),
    /// What it comes to names the path, which needs a variable of the case.
    ByAName,
    Not,
}

enum Step {
    At(N),
    /// the path of this number
    Path(usize),
    /// the term's head over these steps
    Over(N, Vec<usize>),
    Field(usize, Name),
}

#[derive(Default)]
struct Plan {
    /// two terms that are the same go by their path, even if their parts would lead them
    directly: bool,
    steps: Vec<Step>,
    paths: Vec<(N, N)>,
    known: Map<(N, N), Option<usize>>,
    /// a part was led from, or to, another term of its class
    stood_in: bool,
}

impl Plan {
    fn step(&mut self, it: Step) -> Option<usize> {
        self.steps.push(it);
        Some(self.steps.len() - 1)
    }
}

impl Search<'_, '_, '_> {
    /// For two terms that are alike: a well-typed path between them, or between two terms that differ from them by parts that are
    /// the same.
    pub fn a_line(&mut self, a: N, b: N) -> Try<Option<P>> {
        if !self.of_one_type(a, b) {
            return Ok(None);
        } else if let Some(path) = self.by_their_calls(a, b) {
            return Ok(Some(path));
        } else if self.convert(a, b, false) {
            return Ok(Some(self.converts(a, b)));
        }
        for directly in [false, true] {
            let mut plan = Plan {
                directly,
                ..Plan::default()
            };
            if let Some(top) = self.led_by_parts(&mut plan, a, b)
                && (self.lines.tried).insert((a, b, plan.stood_in, plan.paths.clone()))
            {
                self.has_steps()?;
                let work = |s: &mut Self| s.checked(&plan, top, a, b);
                let found = self.on_a_check(work).flatten();
                if found.is_some() {
                    return Ok(found);
                }
            }
        }
        Ok(None)
    }

    /// Two calls of one definition whose arguments are the same need no check, if no type depends on those that differ.
    fn by_their_calls(&mut self, a: N, b: N) -> Option<P> {
        let [x, y] = [a, b].map(|n| self.shown(n));
        let (View::Call(d, _, xs), View::Call(e, _, ys)) = (self.view(x), self.view(y)) else {
            return None;
        };
        let m = &mut *self.tc.m;
        (d == e && xs.len() == ys.len() && !m.is_operation(x) && m.levels_at(x) == m.levels_at(y))
            .then_some(())?;
        let [x, y] = self.on_a_check(|s| [x, y].map(|it| s.call_as_written(it)))?;
        let (mut fronts, mut at) = (Vec::new(), (x, y));
        while at.0 != at.1 {
            let [u, v] = [at.0, at.1].map(|n| self.kid(n, 1));
            let joined = self.is_added(u) && self.is_added(v) && self.same(u, v);
            (u == v || joined && !self.is_leaned_on(at.0, 1)).then_some(())?;
            fronts.push((at, (u != v).then(|| self.explain(u, v))));
            at = (self.kid(at.0, 0), self.kid(at.1, 0));
        }
        let mut path = None;
        for ((u, v), argument) in fronts.into_iter().rev() {
            let parts = (path.map(|p| (0, p)).into_iter()).chain(argument.map(|p| (1, p)));
            path = Some(self.pf(Pf::Along(u, parts.collect(), v), Of::Path(u, v)));
        }
        Some(self.as_path(path?, a, b))
    }

    fn on_a_check<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let brought = self.terms.brought;
        let done = self.unless_deep(|s| s.at_a_look(A_CHECK, work));
        self.terms.brought = brought;
        done?
    }

    fn of_one_type(&mut self, a: N, b: N) -> bool {
        kept!(self.of_lines.one_type, (a, b), {
            let (x, y) = (self.type_of(a), self.type_of(b));
            self.one_type(x, y)
        })
    }

    fn plan(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
        self.descend();
        // (two writings of its type do not move a value)
        let written = self.head(x) == self.head(y) && self.fields(x) == self.fields(y);
        if x == y || written && self.of_one_type(x, y) {
            return plan.step(Step::At(x));
        } else if let Some(&known) = plan.known.get(&(x, y)) {
            return known;
        } else if plan.known.len() > PAIRS {
            return None;
        }
        plan.known.insert((x, y), None);
        let same = self.same(x, y);
        let led = (!(same && plan.directly)).then(|| self.led_by_parts(plan, x, y));
        let codes = [x, y].map(|n| matches!(self.head(n), Head::Code(..) | Head::Unknown(_)));
        let it = led.flatten().or_else(|| match same {
            // (two writings of a code need no path)
            true if codes == [true; 2] && self.convert(x, y, false) => plan.step(Step::At(x)),
            true => {
                plan.paths.push((x, y));
                plan.step(Step::Path(plan.paths.len() - 1))
            }
            false => self.by_others(plan, x, y),
        });
        plan.known.insert((x, y), it);
        it
    }

    fn led_by_parts(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
        if self.congruent(x, y) && !self.kids(x).is_empty() {
            let both = self.side_by_side(x, y);
            let each = both.into_iter().map(|(u, v)| self.plan(plan, u, v));
            if let Some(all) = each.collect() {
                return plan.step(Step::Over(x, all));
            }
        }
        for (of, label) in self.records_of(x) {
            for (other, its) in self.records_of(y) {
                if label == its
                    && of != other
                    && self.alike(of, other)
                    && let Some(whole) = self.plan_whole(plan, of, other)
                {
                    return plan.step(Step::Field(whole, label));
                }
            }
        }
        None
    }

    /// Two records of which a field is wanted go by their own path, if they have one.
    fn plan_whole(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
        let outer = std::mem::replace(&mut plan.directly, true);
        let it = self.plan(plan, x, y);
        plan.directly = outer;
        it
    }

    /// The terms of which it is a field.
    fn records_of(&mut self, x: N) -> Vec<(N, Name)> {
        let mut all = Vec::new();
        if let Head::Proj(label) = self.head(x) {
            all.push((self.kid(x, 0), label));
        }
        for it in self.users_of(x) {
            if let Head::Rec(labels) = self.head(it) {
                let fields = self.fields(it).iter().zip(self.tc.m.terms.labels(labels));
                all.extend(fields.filter(|f| *f.0 == x).map(|f| (it, *f.1)));
            }
        }
        self.toil(all.len() as u64);
        all.truncate(STAND_INS);
        all
    }

    fn by_others(&mut self, plan: &mut Plan, x: N, y: N) -> Option<usize> {
        let [us, vs] = [x, y].map(|it| self.class(it));
        for &u in us.iter().take(STAND_INS) {
            for &v in vs.iter().take(STAND_INS).filter(|&&v| (u, v) != (x, y)) {
                self.toil(1);
                if let Some(it) = self.led_by_parts(plan, u, v) {
                    plan.stood_in = true;
                    return Some(it);
                }
            }
        }
        None
    }

    fn checked(&mut self, plan: &Plan, top: usize, a: N, b: N) -> Option<P> {
        let (mut cx, mut paths) = (self.cx, Vec::new());
        for &(x, y) in &plan.paths {
            let it = self.equation(x, y);
            let path;
            (cx, path) = self.tc.m.assume_so(cx, self.ty(it), false);
            paths.push(path);
        }
        let (under, i) = self.tc.m.assume(cx, Val::INTERVAL);
        let mut values = Vec::<Val>::new();
        for step in &plan.steps[..=top] {
            values.push(match step {
                Step::At(n) => self.shown(*n),
                Step::Path(k) => self.tc.m.ext_at(paths[*k], &[i]),
                Step::Over(n, parts) => {
                    let parts = Vec::from_iter(parts.iter().map(|&k| values[k]));
                    self.rebuilt(*n, &parts)
                }
                Step::Field(k, label) => self.tc.m.proj(values[*k], *label),
            });
        }
        let ty = self.type_of(a);
        let body = quoted(self.tc.m, under, values[top], ty)?;
        self.tc.check(under, body, ty).ok()?;
        let mut ends = [a, b];
        for (end, r) in ends.iter_mut().zip([Val::ZERO, Val::ONE]) {
            let at = self.tc.m.eval_with(cx.env, &[r], body);
            let shown = self.shown(*end);
            if !self.tc.m.conv(cx.depth as usize, ty, at, shown) {
                plan.stood_in.then_some(())?;
                *end = self.read_from(&[*end], at, ty);
            }
        }
        let paths = Vec::from_iter(plan.paths.iter().map(|&(x, y)| self.explain(x, y)));
        Some(self.line(body, values[top], &paths, ends))
    }

    fn line(&mut self, body: Tm, value: Val, paths: &[P], [a, b]: [N; 2]) -> P {
        let named = self.bound_in(value);
        let it = Pf::Line(body, self.cx.depth, named.into(), paths.into());
        self.pf(it, Of::Path(a, b))
    }

    /// `n` computes once `form` stands for its first part, but its type may move with that part.
    pub fn computes_across(&mut self, n: N, form: N) -> Try {
        self.lines.moving.insert(n, form);
        self.lines.some_move.0 = true;
        self.carry(n)
    }

    /// The term under `n` that may compute to another type, and the applications, projections and matches over it, outermost first.
    fn stands_on(&self, mut n: N) -> Option<(N, Vec<N>)> {
        let mut frames = Vec::new();
        while self.lines.moving.get(&n).is_none() {
            matches!(self.head(n), Head::App | Head::Proj(_) | Head::Elim(_)).then_some(())?;
            frames.push(n);
            n = self.kid(n, 0);
        }
        Some((n, frames))
    }

    /// Computes the terms that stand on a moving one, from the first whose type stays.
    pub fn carry(&mut self, n: N) -> Try {
        let mut todo = vec![n];
        while let Some(n) = todo.pop() {
            let Some((on, frames)) = self.stands_on(n).filter(|_| self.lines.carried.insert(n))
            else {
                continue;
            };
            self.has_steps()?;
            let subject = self.kid(on, 0);
            let form = *self.lines.moving.get(&on).expect("it moves");
            let (path, says) = (self.explain(subject, form), self.equation(subject, form));
            let mut it =
                (self.of_lines.carried.get(&(n, on, form)).cloned()).unwrap_or_else(|| {
                    let local = self.tc.m.assume_so(self.cx, self.ty(says), false);
                    let work = |s: &mut Self| s.put_everywhere(n, (subject, form), local);
                    let it = (self.on_a_check(work).flatten())
                        .unwrap_or_else(|| self.carried_along(n, on, local, &frames));
                    self.of_lines.carried.insert((n, on, form), it.clone());
                    it
                });
            let mut paths = vec![path];
            if let Carried::ByAName = it {
                let named = self.as_value(path, self.ty(says));
                (it, paths) = (
                    self.carried_along(n, on, (self.cx, named), &frames),
                    Vec::new(),
                );
            }
            match it {
                Carried::Stays(body, depth, named, end) => {
                    self.see(end);
                    let path =
                        self.pf(Pf::Line(body, depth, named, paths.into()), Of::Path(n, end));
                    self.join(path);
                }
                Carried::Moves(end) => {
                    if let Some(end) = end {
                        self.add(end);
                        self.join_alike(n, end);
                    }
                    let waits = |&it: &N| self.kid(it, 0) == n && self.is_seen(it);
                    todo.extend(self.users_of(n).filter(waits));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Puts the path wherever the subject stands. That is well typed if the type of no variable names the subject.
    fn put_everywhere(
        &mut self,
        n: N,
        (subject, form): (N, N),
        (cx, path): (Cx, Val),
    ) -> Option<Carried> {
        let (ty, head) = (self.type_of(n).some()?, self.type_head(n));
        let waits = self.only_waits(n);
        if waits && head.tag() == Tag::Pi {
            return Some(Carried::Moves(None));
        }
        let mut put = Map::default();
        put.insert(subject, self.shown(form));
        let end = self.with_put(n, &mut put);
        let all = Vec::from_iter(put.sorted().into_iter().map(|it| *it.0));
        let (own, closed) = (
            self.all_parts_of(subject),
            self.shown(subject).flags() & OPEN == 0,
        );
        let mut hidden = self.how.means.careful || closed;
        for x in all.into_iter().filter(|&it| it != subject) {
            let named = closed && matches!(self.head(x), Head::Const(..));
            if named || matches!(self.head(x), Head::Var(..) | Head::Unread(_)) {
                let ty = self.type_of(x).some()?;
                let may = closed || ty.flags() & OPEN != 0;
                let its = may.then(|| self.read_from(&[x], ty, Val::NONE));
                its.is_none_or(|it| self.with_put(it, &mut put) == self.shown(it))
                    .then_some(())?;
                // (a text may hold a subject that is no variable without showing it)
                hidden |= own.contains(&x);
            }
        }
        let its = self.read_from(&[n], ty, Val::NONE);
        let now = self.with_put(its, &mut put);
        if now != self.shown(its) {
            return Some(Carried::Moves(
                (!waits).then(|| self.read_from(&[n], end, now)),
            ));
        }
        let (under, i) = self.tc.m.assume(cx, Val::INTERVAL);
        put.clear();
        put.insert(subject, self.tc.m.ext_at(path, &[i]));
        let at = self.with_put(n, &mut put);
        let body = quoted(self.tc.m, under, at, Val::NONE)?;
        if hidden {
            self.tc.check(under, body, ty).ok()?;
        }
        let end = self.read_from(&[n], end, ty);
        Some(Carried::Stays(
            body,
            self.cx.depth,
            self.bound_in(at).into(),
            end,
        ))
    }

    /// What it comes to at another type is of no use: it is no projection, and is only applied, projected or matched.
    fn only_waits(&self, n: N) -> bool {
        !matches!(self.head(n), Head::Proj(_)) && self.users_of(n).all(|it| self.kid(it, 0) == n)
    }

    fn all_parts_of(&mut self, n: N) -> Set<N> {
        let (mut todo, mut all) = (vec![n], Set::default());
        while let Some(n) = todo.pop() {
            if all.insert(n) {
                todo.extend(self.kids(n));
            }
        }
        self.toil(all.len() as u64);
        all
    }

    fn carried_along(&mut self, n: N, on: N, path: (Cx, Val), frames: &[N]) -> Carried {
        let work = |s: &mut Self| {
            let mut ways = [true, false].into_iter();
            ways.find_map(|all| s.carried_across(n, on, path, frames, all))
        };
        self.on_a_check(work).flatten().unwrap_or(Carried::Not)
    }

    /// `path` is a variable of `cx`, which is the context in hand if the variable lasts. An argument whose type moves is moved along.
    /// `all`: the cases of a match around move wherever they name the subject. None if the line is ill typed.
    fn carried_across(
        &mut self,
        n: N,
        on: N,
        (cx, path): (Cx, Val),
        frames: &[N],
        all: bool,
    ) -> Option<Carried> {
        let (under, i) = self.tc.m.assume(cx, Val::INTERVAL);
        let (mut at, mut moved) = (self.tc.m.ext_at(path, &[i]), Vec::new());
        let mut put = Map::default();
        put.insert(self.kid(on, 0), at);
        for &it in [on].iter().chain(frames.iter().rev()) {
            let mut parts = Vec::from_iter(self.kids(it).iter().map(|&k| self.shown(k)));
            let ty = self.tc.m.type_of(at);
            parts[0] = at;
            if self.head(it) == Head::App {
                let (dom, was) = (self.tc.term_pi(ty)?.0, self.type_of(self.kid(it, 1)));
                if was == Val::NONE || !self.tc.m.conv_ty(under.depth as usize, dom, was) {
                    let with_it = self.with_put(self.kid(it, 1), &mut put);
                    let written = quoted(self.tc.m, under, with_it, dom)?;
                    let may =
                        with_it != parts[1] || self.form(self.kid(it, 1)) == Some(self.kid(it, 1));
                    if may && self.tc.check(under, written, dom).is_ok() {
                        parts[1] = with_it;
                    } else if cx.depth > self.cx.depth {
                        return Some(Carried::ByAName);
                    } else {
                        let (x, ty) = self.moved_along(under, parts[1], dom)?;
                        parts[1] = self.tc.m.eval_in(under.env, x);
                        moved.push([x, ty]);
                    }
                }
            }
            at = match self.head(it) {
                // (its parameters and indices are those of what it now takes apart)
                Head::Elim(sort) if it != on => {
                    let cases = match all {
                        true => self.with_put(self.kid(it, 1), &mut put),
                        false => parts[1],
                    };
                    let m = &mut *self.tc.m;
                    let (ty, cases) = (m.force(ty), m.elim_part(cases, None));
                    (ty.tag() == Tag::Data && m.aux(ty) == m.aux(cases)).then_some(())?;
                    let (own, params) = (m.parts(cases), m.params(ty));
                    let rest = own.from(2 + params.len()).iter();
                    let cases = m.like(cases, own.to(2).iter().chain(params.iter()).chain(rest));
                    m.elim(sort, cases, m.indices(ty), at)
                }
                _ => self.rebuilt(it, &parts),
            };
        }
        let (ty, now) = (self.type_of(n), self.tc.m.type_of(at));
        let stays = self.tc.m.conv_ty(under.depth as usize, ty, now);
        if !stays && self.only_waits(n) {
            return Some(Carried::Moves(None));
        }
        let body = quoted(self.tc.m, under, at, Val::NONE)?;
        if stays {
            self.tc.check(under, body, ty).ok()?;
            let start = self.tc.m.eval_with(cx.env, &[Val::ZERO], body);
            let shown = self.shown(n);
            (self.tc.m.conv(cx.depth as usize, ty, start, shown)).then_some(())?;
        }
        let now = quoted(self.tc.m, under, now, Val::NONE)?;
        let [end, now] = [body, now].map(|t| self.tc.m.eval_with(cx.env, &[Val::ONE], t));
        let end = self.read_from(&[n], end, now);
        if !stays {
            return Some(Carried::Moves(Some(end)));
        }
        for both in moved {
            let [x, ty] = both.map(|t| self.tc.m.eval_with(cx.env, &[Val::ONE], t));
            let (says, by) = (self.stated(ty), self.val(x, ty));
            _ = self.know(says, by, From::Case);
        }
        Some(Carried::Stays(
            body,
            self.cx.depth,
            self.bound_in(at).into(),
            end,
        ))
    }

    /// The value of the term, with what `put` has in place of its parts.
    fn with_put(&mut self, n: N, put: &mut Map<N, Val>) -> Val {
        self.descend();
        kept!(put, n, {
            let (kids, mut moves) = (self.kids(n).to_vec(), false);
            let parts = Vec::from_iter(kids.into_iter().map(|it| {
                let v = self.with_put(it, put);
                moves |= v != self.shown(it);
                v
            }));
            match moves {
                true => self.rebuilt(n, &parts),
                false => self.shown(n),
            }
        })
    }

    /// As terms: `x`, which has the type `ty` at 0, moved to the dimension that `under` binds last; and `ty`.
    fn moved_along(&mut self, under: Cx, x: Val, ty: Val) -> Option<(Tm, Tm)> {
        let m = &mut *self.tc.m;
        let ty = quoted(m, under, ty, Val::NONE)?;
        let outer = m.outer(under, under.depth - 1);
        let start = m.eval_with(outer.env, &[Val::ZERO], ty);
        let (x, line) = (quoted(m, under, x, start)?, m.shifted(ty, 1, 1));
        let [zero, i] = [Node::Zero, Node::Var(0)].map(|it| m.out().mk(it));
        Some((m.out().mk(Node::Coe([zero, i, line, x])), ty))
    }
}
