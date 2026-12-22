// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What would fit a blank that is left open: comparisons that nothing forces, for notes alone.

use super::cases::{beneath, under_cases};
use super::{Asked, Pair, Spine, ask};
use crate::El;
use antt_values::{Entry, Kind, Lenv, Machine, Open, Scope, Set, Tag, Val, View};

#[derive(Clone, Copy)]
pub enum Guess {
    /// two calls of one definition have equal arguments
    Calls,
    /// two eliminators are stuck on the same
    Cases,
    /// a blank does not look at arguments that are no distinct variables
    Places,
}

fn pair(depth: u32, ty: Val, a: Val, b: Val) -> Pair {
    let (ty, more) = (ty.some(), 0);
    Pair {
        depth,
        ty,
        a,
        b,
        more,
    }
}

/// The comparisons to make in the place of one that waits, in order.
pub fn guessed(el: &mut El, part: Pair, how: Guess) -> Vec<Pair> {
    let mut found = Vec::new();
    match how {
        Guess::Calls => {
            let whole = super::as_it_was_asked(el, part);
            return arguments_of_calls(el, whole);
        }
        Guess::Cases => {
            let [a, b] = [part.a, part.b].map(|v| el.m.force(v));
            let [stuck, rigid] = if el.m.blocker(a).is_some() {
                [a, b]
            } else {
                [b, a]
            };
            if let Some((t, frames)) = under_cases(el.m, stuck)
                && let Some(u) = beneath(el.m, rigid, &frames)
            {
                let [of, ty] = [t, u].map(|v| el.m.type_of(v));
                found.extend([
                    pair(part.depth, Val::NONE, of, ty),
                    pair(part.depth, ty, t, u),
                ]);
            }
        }
        Guess::Places => {
            let both = [part.a, part.b].map(|v| el.m.force(v));
            for [met, other] in [both, [both[1], both[0]]] {
                if let Some((flex, depth)) = at_new_variables(el.m, met, part.depth) {
                    // (nor does its type)
                    let [of, ty] = [flex, met].map(|v| el.m.type_of(v));
                    let typed = of != Val::NONE && ty != Val::NONE;
                    found.extend(typed.then(|| pair(depth, Val::NONE, of, ty)));
                    found.push(Pair {
                        depth,
                        a: flex,
                        b: other,
                        ..part
                    });
                }
            }
        }
    }
    found
}

/// The arguments of the first calls of one definition that the two sides show at each place.
pub fn arguments_of_calls(el: &mut El, whole: Pair) -> Vec<Pair> {
    let (mut seen, mut found) = (Set::default(), Vec::new());
    calls(el, whole.depth, [whole.a, whole.b], &mut seen, &mut found);
    found
}

fn calls(el: &mut El, depth: u32, both: [Val; 2], seen: &mut Set<[Val; 2]>, found: &mut Vec<Pair>) {
    let [a, b] = both.map(|v| el.m.to_call(v));
    if a == b || el.m.open_in(a).max(el.m.open_in(b)) == Open::Nothing || !seen.insert([a, b]) {
        return;
    }
    el.m.deeper();
    let objects = a.tag() > Tag::Lit && b.tag() > Tag::Lit;
    let alike =
        objects && (el.m.header(a) == el.m.header(b) || [a, b].map(Val::tag) == [Tag::Pi; 2]);
    match (el.m.view(a), el.m.view(b)) {
        (View::Call(_, f, xs), View::Call(_, g, ys)) if alike => {
            let (of, levels) = (el.m.function(a).0, |lv: Lenv| {
                el.m.terms.levels(lv.levels())
            });
            let universes = levels(f).iter().zip(levels(g));
            let mut all =
                Vec::from_iter(universes.map(|(&l, &m)| {
                    pair(depth, Val::NONE, el.m.universe_at(l), el.m.universe_at(m))
                }));
            for (k, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                all.push(pair(depth, el.m.along(of, xs.to(k), true), x, y));
            }
            if all.iter().all(|&it| ask(el, it) != Asked::No) {
                return found.extend(all);
            }
        }
        (View::Pi(..), View::Pi(..)) => {
            let doms = [a, b].map(|v| el.m.pi_dom(v));
            calls(el, depth, doms, seen, found);
            // (what names the variable is compared only when the domains hold)
            let names =
                |v| matches!(el.m.view(v), View::Pi(_, cod) if el.m.terms.mentions(cod, 0, 1));
            let apart = (names(a) || names(b))
                && ask(el, pair(depth, Val::NONE, doms[0], doms[1])) != Asked::Yes;
            let [(class, x), (other, y)] = doms.map(|dom| el.m.variable(depth, dom));
            if !apart && class == other && class != Entry::Proof {
                let cods = [el.m.pi_cod(a, x), el.m.pi_cod(b, y)];
                calls(el, depth + 1, cods, seen, found);
            }
        }
        (
            View::Data(..)
            | View::Record(..)
            | View::Con(..)
            | View::Rec(..)
            | View::Rigid(..)
            | View::App(..),
            _,
        ) if alike && !a.waits() => {
            for (x, y) in el.m.parts(a).iter().zip(el.m.parts(b).iter()) {
                calls(el, depth, [x, y], seen, found);
            }
        }
        _ => {}
    }
    let first = match [a, b].map(|v| el.m.head_call(v).0) {
        [Some(d), Some(e)] => el.m.precedence(d, e),
        [d, e] => d.is_some().cmp(&e.is_some()),
    };
    if a.waits() || b.waits() {
        let a = if first.is_ge() { el.m.step(a) } else { a };
        let b = if first.is_le() { el.m.step(b) } else { b };
        calls(el, depth, [a, b], seen, found);
    }
}

/// The type of two paths, if the part is the two at its dimensions from `depth` on.
fn before_eta(m: &mut Machine, depth: u32, both: [Val; 2], part: Pair) -> Option<Val> {
    let dims = [part.a, part.b].into_iter().find_map(|v| {
        let v = m.open(v);
        let View::ExtApp(_, dims) = m.view(v) else {
            return None;
        };
        let its = |(r, l)| matches!(m.view(r), View::Dim(x) if m.level_of_atom(x) == l);
        let all = dims.len() as u32 == part.depth - depth && dims.iter().zip(depth..).all(its);
        all.then_some(dims)
    })?;
    let ty = (both.into_iter().filter(|v| v.neutral())).find_map(|v| m.type_of(v).some())?;
    let head = m.force(ty);
    matches!(m.view(head), View::Ext(n, ..) if n as usize == dims.len()).then_some(())?;
    let mut same = |(path, side)| {
        let there = m.ext_app(path, dims, Val::NONE);
        part.ty
            .is_some_and(|of| m.conv(part.depth as usize, of, there, side))
    };
    (both.into_iter().zip([part.a, part.b]).all(&mut same)).then_some(ty)
}

/// The pair as the comparison that was asked shows it: with the calls that were unfolded on the way.
pub fn as_it_stood(el: &mut El, part: Pair) -> Pair {
    // (what an open blank is applied to is why it waits)
    let [a, b] = [part.a, part.b].map(|v| {
        (el.m.open_in(v) == Open::Terms).then_some(())?;
        let forced = el.m.within(256, |m| m.force(v))?;
        let applied = |it: Spine| it.applied == it.frames.len();
        Spine::of(el.m, forced)
            .is_some_and(applied)
            .then_some(forced)
    });
    if a.or(b).is_some() {
        let (a, b) = (a.unwrap_or(part.a), b.unwrap_or(part.b));
        return Pair { a, b, ..part };
    }
    let whole = (part.more > 0).then(|| super::as_it_was_asked(el, part));
    let (mut todo, [a, b]) = (
        Vec::from_iter(whole.map(|it| [it.a, it.b])),
        [part.a, part.b],
    );
    for _ in 0..64 {
        let Some(both) = todo.pop() else { break };
        let [x, y] = both.map(|v| el.m.to_call(v));
        let alike = |m: &mut Machine| [x, y].map(|v| m.force(v)) == [a, b].map(|v| m.force(v));
        match (el.m.view(x), el.m.view(y)) {
            _ if el.m.within(256, alike) == Some(true) => {
                // (a blank at its arguments shows why it waits)
                let applied =
                    |v| super::Spine::of(el.m, v).is_some_and(|s| s.applied == s.frames.len());
                let [a, b] =
                    [(a, x), (b, y)].map(|(now, was)| if applied(now) { now } else { was });
                return Pair { a, b, ..part };
            }
            _ if let Some(depth) = whole.map(|it| it.depth).filter(|it| *it < part.depth)
                && let Some(Some(ty)) =
                    el.m.within(4096, |m| before_eta(m, depth, [x, y], part)) =>
            {
                let (ty, a, b) = (Some(ty), x, y);
                return Pair {
                    depth,
                    ty,
                    a,
                    b,
                    ..part
                };
            }
            (View::Call(.., xs), View::Call(.., ys))
            | (View::Data(.., xs), View::Data(.., ys))
            | (View::Record(.., xs), View::Record(.., ys))
            | (View::Rigid(.., xs), View::Rigid(.., ys))
            | (View::Con(_, xs), View::Con(_, ys))
            | (View::App(_, xs), View::App(_, ys))
                if !xs.is_empty() && !ys.is_empty() && el.m.header(x) == el.m.header(y) =>
            {
                todo.extend(xs.iter().zip(ys.iter()).map(<[Val; 2]>::from));
            }
            _ => {}
        }
    }
    part
}

/// The blank with a new variable for each argument that is none, or stands again; and the first level that is free.
fn at_new_variables(m: &mut Machine, v: Val, from: u32) -> Option<(Val, u32)> {
    let spine = Spine::of(m, v).filter(|it| it.frames.iter().all(|&f| m.kind(f) == Kind::App))?;
    let (own, at, mut seen, mut depth) = (
        m.row(spine.id).cx,
        m.place_of(spine.head),
        Set::default(),
        from,
    );
    let mut variable = |m: &mut Machine, x: Val| {
        let x = super::solve::as_an_entry(m, x, crate::wait::Stage::Last);
        match m.view(x) {
            View::Var(l) | View::Dim(l) | View::CofVar(l) if seen.insert(l) => x,
            view => {
                depth += 1;
                match view {
                    View::Zero | View::One | View::Dim(_) => Val::dim(depth - 1),
                    _ if m.is_cof(x) => Val::cof_var(depth - 1),
                    _ => m.var(depth as usize - 1, Val::NONE),
                }
            }
        }
    };
    let mut place = Scope::empty(at.lv);
    for (x, l) in m.entries_from(at.list, 0).into_iter().zip(0..) {
        let bound = matches!(m.entry_at(own, l), Entry::Var | Entry::Dim | Entry::Cof);
        let x = if bound { variable(m, x) } else { x };
        place = m.push_on(place, x);
    }
    let args = Vec::from_iter(spine.frames.iter().flat_map(|&f| m.parts(f).from(1).iter()));
    // (what lies behind a proof has its type on that face alone)
    (!args.contains(&Val::STAR)).then_some(())?;
    super::solve::extended(m, spine.id, args.len())?;
    let args = Vec::from_iter(args.into_iter().map(|x| variable(m, x)));
    let head = m.blank(spine.id, place);
    (depth > from).then(|| (m.apps(head, args), depth))
}
