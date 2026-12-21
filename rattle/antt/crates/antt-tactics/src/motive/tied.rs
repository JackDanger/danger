// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The occurrences that typing ties to the term. At first each occurrence is a variable of its own. As long as the body is refused as a type, the refusal
//! shows two values that have to be equal, and these tell which variables have to be one and which have to be the term again.

use super::Search;
use super::toll::{Mended, Toll};
use crate::Tc;
use antt_values::value::OPEN;
use antt_values::{
    Binder, Cx, FIELDS, Kind, Machine, Map, Puts, Reach, Run, Scope, Set, Tag, Tm, Val, View,
};

/// In place of an occurrence's number: the term.
const TIED: u32 = u32::MAX;

pub(super) struct Tied {
    root: Cx,
    /// the root, the motive's variable (number 0), and a variable for each occurrence
    cx: Cx,
    /// the term, in the root
    a: Tm,
    /// of each occurrence, another of its group, itself if it names the group, or `TIED`
    with: Vec<u32>,
}

/// Two values that have to be equal, at a type or (`NONE`) as types.
#[derive(Clone, Copy)]
struct Pair {
    sides: [Val; 2],
    ty: Val,
    depth: u32,
    /// the values of `Tied::cx`, and the term, under the faces around the pair
    env: Scope,
    a: Val,
    /// The term is stuck: it computes with nothing around it, so it differs from a variable by its name alone.
    stuck: bool,
}

/// What a look at both sides of a pair shows.
#[derive(Default)]
struct Shown {
    /// [`Pair::stuck`]
    stuck: bool,
    /// occurrences that stand opposite each other
    together: Vec<[u32; 2]>,
    /// those that have to be the term, whatever stands for the others
    tied: Vec<u32>,
    seen: Set<[Val; 2]>,
}

impl Tied {
    pub(super) fn new(tc: &mut Tc, search: &Search, n: u32) -> Tied {
        let (root, a, ty) = (search.root, search.target.a, search.target.ty);
        tc.spend(n.into());
        let cx = (0..n).fold(search.start, |cx, _| tc.m.assume(cx, ty).0);
        Tied {
            root,
            cx,
            a: tc.m.quote_at(root, a, ty),
            with: (0..=n).collect(),
        }
    }

    /// Where the body is to stand: occurrence number k, from 1, is the variable that lies k levels above the motive's.
    pub(super) fn cx(&self) -> Cx {
        self.cx
    }

    /// `body` has a variable for each of its `count` occurrences; those past the last number share that one. Gives the body under the motive's variable alone,
    /// and how many occurrences are the term again. None: all are, or the motive's own variable is tied, or no occurrence is to blame for a refusal.
    pub(super) fn freed(
        mut self,
        tc: &mut Tc,
        (body, count): (Tm, u64),
        priced: bool,
    ) -> Option<(Tm, u64)> {
        let n = self.with.len() as u64 - 1;
        let nodes = if priced { self.nodes(tc, body) } else { 0 };
        let price = n + 2 * nodes;
        let (mut tied, mut toll) = (0, Toll::new(n as u32 + 1));
        // (a charge above what is left ends the search, and counts as no more than it takes for that)
        let pays = |tc: &mut Tc, checks: u64, typing: u64| {
            let left = tc.m.meter.left() / crate::tc::UNITS + 1;
            tc.spend((price + typing).saturating_mul(checks).min(left));
        };
        pays(tc, 1, 0);
        while tied < count && self.of(0) != TIED {
            let candidate = self.written(tc, body, false);
            let began = tc.steps();
            if tc.sort(self.cx, candidate).is_ok() {
                return Some((self.written(tc, body, true), tied));
            }
            let typing = tc.steps() - began;
            let written = priced.then(|| self.written_in(tc, [body, candidate]));
            let Some(mut part) = self.mend(tc) else {
                pays(tc, 1, typing);
                return None;
            };
            for k in written.into_iter().flatten() {
                match k {
                    TIED => part.tied_before += 1,
                    k => part.shows.push(k),
                }
            }
            tied = (1..=n as u32).filter(|&k| self.of(k) == TIED).count() as u64;
            tied += count.saturating_sub(n) * u64::from(self.of(n as u32) == TIED);
            let checks = if priced {
                toll.of(part, tied < count)
            } else {
                1
            };
            pays(tc, checks, typing);
        }
        None
    }

    /// The size of the body. What holds an occurrence counts as a tree, and so does any other part of under 255 nodes; a larger one counts as a graph.
    fn nodes(&self, tc: &Tc, body: Tm) -> u64 {
        let (terms, n) = (tc.m.terms, self.with.len() as u32);
        let (mut all, mut todo, mut known) = (0, vec![(body, 0)], Map::default());
        // (no more can be paid)
        let most = tc.m.meter.left() / crate::tc::UNITS;
        while let Some((t, under)) = todo.pop().filter(|_| all <= most) {
            if terms.mentions(t, under, under + n) {
                all += 1;
                todo.extend(terms.kids(t).map(|it| (it.0, under + it.1)));
            } else {
                all += *known.entry(t).or_insert_with(|| match terms.weight(t) {
                    u8::MAX => terms.sizes(t, 1 << 20).0,
                    small => small.into(),
                });
            }
        }
        all
    }

    /// The number that names the group of `k`, or `TIED`.
    fn of(&mut self, mut k: u32) -> u32 {
        while k != TIED && self.with[k as usize] != k {
            let next = self.with[k as usize];
            self.with[k as usize] = *self.with.get(next as usize).unwrap_or(&TIED);
            k = next;
        }
        k
    }

    /// The body with the term at each tied occurrence and one variable for each group. `one`: under the motive's variable alone, which stands for all groups.
    fn written(&mut self, tc: &mut Tc, body: Tm, one: bool) -> Tm {
        let (root, from) = (self.root.depth, self.cx.depth);
        let to = if one { root + 1 } else { from };
        let all = Vec::from_iter((0..from - root).map(|k| self.of(k)));
        let a = tc.m.shift(self.a, to - root);
        let put = |m: &mut Machine, l: u32| match all[(l - root) as usize] {
            TIED => Some(a),
            k => Some(m.out().var(if one { 0 } else { to - 1 - root - k })),
        };
        (tc.m.moved_by(body, [from, to, root], &put)).expect("each variable has a place")
    }

    /// The number of the occurrence whose variable `v` is.
    fn number(&self, tc: &Tc, v: Val) -> Option<u32> {
        match tc.m.view(v) {
            View::Var(l) if l < self.cx.depth => l.checked_sub(self.root.depth),
            _ => None,
        }
    }

    /// The occurrences that stand in these values, ascending.
    fn named(&self, tc: &mut Tc, all: &[Val]) -> Vec<u32> {
        self.named_so(tc, all, false)
    }

    /// `types`: also those in the types of variables that the body binds.
    fn named_so(&self, tc: &mut Tc, all: &[Val], types: bool) -> Vec<u32> {
        let (mut todo, mut seen, mut found) = (all.to_vec(), Set::default(), Vec::new());
        while let Some(v) = todo.pop() {
            if v.flags() & OPEN == 0 || !seen.insert(v) {
                continue;
            }
            tc.m.meter.walk(1);
            match tc.m.view(v) {
                View::Var(l) if types && l >= self.cx.depth => todo.push(tc.m.type_of(v)),
                View::Var(_) => found.extend(self.number(tc, v)),
                View::Blank(..) => {}
                _ if tc.m.kind(v) == Kind::Link => {}
                _ => todo.extend(tc.m.parts(v).iter()),
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    }

    /// The two values that the last refusal compared; `Err`: the one value that it shows. A constructor that is refused for its indices gives the type that
    /// it builds and the type that is asked of it.
    fn refused(&self, tc: &mut Tc) -> Result<Pair, Val> {
        let ((_, depth, mut sides), by) = (tc.m.refused, tc.m.refused_by());
        if let View::Data(d, sort, lv, _) = tc.m.view(by.at) {
            let (params, built) = (tc.m.params(by.at), tc.m.parts(sides[0]));
            let all = Vec::from_iter(params.iter().chain(built.iter()));
            sides = [tc.m.data_value(d, sort, lv, &all), by.at];
        }
        if sides[1] == Val::NONE {
            return Err(sides[0]);
        }
        let (list, lv) = (tc.m.refused_under(), self.cx.env.lv);
        // (an end of a bound path comes from its type, so it shows only in what has been computed)
        if self.named(tc, &sides).is_empty() {
            let x = tc.m.at_level(Scope { list, lv }, self.root.depth);
            sides = sides.map(|it| tc.m.replaced(it, &[(x, x)]));
        }
        let front = tc.m.cut(list, self.root.depth);
        let a = tc.m.eval_in(Scope { list: front, lv }, self.a);
        Ok(Pair {
            env: Scope { list, lv },
            a,
            stuck: tc.m.force(a).stuck(),
            sides,
            ty: by.compared.1,
            depth: depth.max(by.compared.0),
        })
    }

    /// Of each occurrence in the refused text, its group or `TIED`. The text is sought in the candidate, and the body beside it tells the occurrences.
    fn written_in(&mut self, tc: &Tc, both: [Tm; 2]) -> Vec<u32> {
        let (terms, n, (refused, depth, _)) = (tc.m.terms, self.with.len() as u32, tc.m.refused);
        let (mut todo, mut seen) = (vec![(both, 0)], Set::default());
        while let Some(([body, now], under)) = todo.pop() {
            if now == refused && self.cx.depth + under == depth {
                let all = terms.all_free(body).into_iter();
                let own = |x: u32| (n - 1).checked_sub(x.checked_sub(under)?);
                return all.filter_map(own).map(|k| self.of(k)).collect();
            }
            let form = |t| (terms.tag(t), terms.children(t).len());
            let holds = terms.mentions(body, under, under + n) && form(body) == form(now);
            if holds && seen.insert((body, under)) {
                let (from, kids) = (todo.len(), terms.kids(body).zip(terms.kids(now)));
                todo.extend(kids.map(|(a, b)| ([a.0, b.0], under + a.1)));
                todo[from..].reverse();
            }
        }
        Vec::new()
    }

    /// Joins or ties occurrences after a refusal. None: no occurrence is to blame for it.
    fn mend(&mut self, tc: &mut Tc) -> Option<Mended> {
        let (text, depth, _) = tc.m.refused;
        let pair = self.refused(tc);
        let [a, b, ty] = pair.map_or_else(|it| [it; 3], |it| [it.sides[0], it.sides[1], it.ty]);
        let [left, right] = [a, b].map(|it| self.named(tc, &[it, ty]));
        let mut named = [&left[..], &right[..]].concat();
        named.sort_unstable();
        named.dedup();
        let level = |x: u32| (depth - 1 - x).checked_sub(self.root.depth);
        let written = tc.m.terms.all_free(text).into_iter().filter_map(level);
        let written = Vec::from_iter(written.filter(|&k| (k as usize) < self.with.len()));
        let (tied, joined) = match pair {
            Ok(pair) if !named.is_empty() => {
                match self.cure(tc, pair, &named, left.is_empty() || right.is_empty()) {
                    Some(cure) => cure,
                    // (the types of bound variables bear on it too: all that may be to blame move together, and if they do already, are tied)
                    None => {
                        let mut all = self.named_so(tc, &[a, b, ty], true);
                        all.extend(written);
                        all.sort_unstable();
                        all.dedup();
                        if let [one] = all[..] {
                            (vec![one], Vec::new())
                        } else {
                            (all.iter()).for_each(|&k| self.with[k as usize] = all[0]);
                            (Vec::new(), all.iter().map(|&k| [all[0], k]).collect())
                        }
                    }
                }
            }
            // (a type that is stuck: the occurrence that it waits on, else all that it names)
            Err(_) if !named.is_empty() => {
                let ty = tc.m.force(ty);
                let head = tc.m.stuck_head(ty);
                (
                    self.number(tc, head).map_or(named.clone(), |it| vec![it]),
                    Vec::new(),
                )
            }
            // (the values name none: those in the refused text)
            _ => ((!written.is_empty()).then_some(written)?, Vec::new()),
        };
        tied.iter().for_each(|&k| self.with[k as usize] = TIED);
        Some(Mended {
            shows: named,
            tied_before: 0,
            on_both_sides: pair.is_ok() && !left.is_empty() && !right.is_empty(),
            joined,
            tied,
        })
    }

    /// Whether the sides convert once `to(k)` is put for each occurrence `k` of `named`.
    fn holds(&self, tc: &mut Tc, pair: Pair, named: &[u32], to: impl Fn(u32) -> u32) -> bool {
        let (mut puts, mut reach) = (Puts::default(), Reach::default());
        let variable = |tc: &Tc, k| tc.m.at_level(pair.env, self.root.depth + k);
        for &k in named.iter().filter(|&&k| to(k) != k) {
            let new = if to(k) == TIED {
                pair.a
            } else {
                variable(tc, to(k))
            };
            let old = variable(tc, k);
            puts.add(tc.m, old, new);
        }
        let all = [pair.ty, pair.sides[0], pair.sides[1]];
        let [ty, a, b] = all.map(|v| tc.m.put(v, &mut puts, &mut reach));
        match ty {
            Val::NONE => tc.m.conv_ty(pair.depth as usize, a, b),
            _ => tc.m.conv(pair.depth as usize, ty, a, b),
        }
    }

    /// The occurrences to tie, and pairs that go together. If one variable for all serves, none is tied and groups are joined here: those that stand opposite
    /// each other if that is enough, else all. Otherwise the fewest that serve are tied, and of several choices of that size all, so that the order of the
    /// occurrences decides nothing. `alone`: one side names none. None: the pair differs whatever is put for those that it names.
    fn cure(
        &mut self,
        tc: &mut Tc,
        pair: Pair,
        named: &[u32],
        alone: bool,
    ) -> Option<(Vec<u32>, Vec<[u32; 2]>)> {
        let mut shown = Shown {
            stuck: pair.stuck,
            ..Shown::default()
        };
        self.compare(tc, &mut shown, pair.sides, (pair.depth, true));
        // (with these tied, and one variable for all others)
        let serves = |it: &Tied, tc: &mut Tc, tied: &[u32]| {
            let free = named.iter().find(|k| !tied.contains(k)).copied();
            let to = |k| {
                if tied.contains(&k) {
                    TIED
                } else {
                    free.unwrap_or(k)
                }
            };
            it.holds(tc, pair, named, to)
        };
        if named.len() > 1 && serves(self, tc, &[]) {
            for &[j, k] in &shown.together {
                let [j, k] = [j, k].map(|it| self.of(it));
                self.with[j.max(k) as usize] = j.min(k);
            }
            let now = Vec::from_iter(named.iter().map(|&k| self.of(k)));
            let to = |k| now[named.binary_search(&k).expect("it is named")];
            if now == named || !self.holds(tc, pair, named, to) {
                (named.iter()).for_each(|&k| self.with[k as usize] = named[0]);
                shown.together = named.iter().map(|&k| [named[0], k]).collect();
            }
            return Some((Vec::new(), shown.together));
        }
        serves(self, tc, named).then_some(())?;
        // (what goes with a tied one is tied, if the term computes with nothing)
        let mut tied = shown.tied;
        while let Some(&more) = (shown.together.iter().filter(|_| pair.stuck))
            .find(|[j, k]| tied.contains(j) != tied.contains(k))
        {
            tied.extend(more);
        }
        // (opposite a side that names none, each is tried by itself: it is tied if it cannot be the only free one)
        if alone && (tied.is_empty() || !serves(self, tc, &tied)) {
            let without = |k| Vec::from_iter(named.iter().copied().filter(|&it| it != k));
            tied =
                Vec::from_iter((named.iter().copied()).filter(|&k| !serves(self, tc, &without(k))));
            if !serves(self, tc, &tied) {
                tied = named.to_vec();
            }
            return Some((tied, Vec::new()));
        }
        let rest = Vec::from_iter(named.iter().copied().filter(|k| !tied.contains(k)));
        for size in usize::from(tied.is_empty())..rest.len() {
            let (mut chosen, mut any) = (Vec::from_iter(0..size), None);
            loop {
                tc.spend(1);
                let these = chosen.iter().map(|&k| rest[k]);
                let these = Vec::from_iter(tied.iter().copied().chain(these));
                if serves(self, tc, &these) {
                    any.get_or_insert_with(Vec::new).extend(these);
                }
                if !next_choice(&mut chosen, rest.len()) {
                    break;
                }
            }
            if let Some(all) = any {
                (shown.together).retain(|it| !it.iter().any(|k| all.contains(k)));
                return Some((all, shown.together));
            }
        }
        Some((named.to_vec(), Vec::new()))
    }

    /// Walks both values side by side, as far as they have one form, and notes the occurrences that stand opposite each other or opposite something else.
    /// `firm`: no value for an occurrence changes the forms around, so such a difference stays.
    fn compare(&self, tc: &mut Tc, out: &mut Shown, both: [Val; 2], (d, firm): (u32, bool)) {
        tc.m.meter.probe();
        let open = (both[0].flags() | both[1].flags()) & OPEN != 0;
        if both[0] == both[1] || !open || !out.seen.insert(both) {
            return;
        }
        tc.m.deeper();
        let ([a, b], stuck) = (both.map(|v| tc.m.force(v)), out.stuck);
        let mut each = |tc: &mut Tc, all: Vec<[Val; 2]>, d, firm| {
            (all.into_iter()).for_each(|it| self.compare(tc, out, it, (d, firm)))
        };
        let zip = |tc: &Tc, [a, b]: [Val; 2], from| {
            let [a, b] = [a, b].map(|it| tc.m.parts(it).from(from));
            Vec::from_iter(a.iter().zip(b.iter()).map(|(a, b)| [a, b]))
        };
        let alike = |tc: &Tc, a: Val, b: Val| {
            a.tag() > Tag::Lit
                && tc.m.kind(a) != Kind::ExtLam
                && a.tag() == b.tag()
                && tc.m.header(a) == tc.m.header(b)
        };
        if a.stuck() && b.stuck() {
            let ty = tc.m.type_of(a);
            if tc.m.only_element(d, ty).is_some() {
                return;
            }
            let (mut heads, mut frames) = ([a, b], Vec::new());
            while tc.m.is_frame(heads[0]) && alike(tc, heads[0], heads[1]) {
                frames.extend(zip(tc, heads, 1));
                heads = heads.map(|it| tc.m.force(tc.m.part(it, 0)));
            }
            let ends = heads.map(|it| tc.m.stuck_head(it));
            match (heads == ends, ends.map(|it| self.number(tc, it))) {
                (true, [Some(j), Some(k)]) => {
                    each(tc, frames, d, firm && stuck);
                    out.together.push([j, k]);
                }
                (true, [None, None]) => {
                    if alike(tc, heads[0], heads[1]) && heads[0].tag() != Tag::Var {
                        frames.extend(zip(tc, heads, 0));
                    }
                    each(tc, frames, d, firm);
                }
                (whole, [Some(k), None] | [None, Some(k)]) if firm => {
                    each(
                        tc,
                        if whole && stuck { frames } else { Vec::new() },
                        d,
                        firm,
                    );
                    out.tied.push(k);
                }
                _ => {}
            }
            return;
        }
        let m = &mut *tc.m;
        let pairs = match (m.view(a), m.view(b)) {
            (View::Pi(..), View::Pi(..)) => {
                let doms = [a, b].map(|it| m.pi_dom(it));
                let dom = m.force(doms[0]);
                let x = m.variable(d, dom).1;
                let cods = [a, b].map(|it| m.pi_cod(it, x));
                return each(tc, vec![doms, cods], d + 1, firm);
            }
            // (a partial element is not computed without its face)
            _ if alike(tc, a, b) && tc.m.kind(a) == Kind::Delay => {
                let [a, b] = [a, b].map(|it| tc.m.part(it, 0));
                match alike(tc, a, b) && tc.m.is_closure(a) {
                    true => zip(tc, [a, b], 0),
                    false => return,
                }
            }
            _ if alike(tc, a, b) => zip(tc, [a, b], 0),
            (View::Ext(n, _, x), View::Ext(k, _, y)) if (n, x.len()) == (k, y.len()) => {
                let dims = tc.m.new_dims(d, a);
                let mut all = vec![[a, b].map(|it| tc.m.family(it, dims))];
                let [x, y] = [a, b].map(|it| tc.m.boundary(it, dims));
                for k in (0..x.len()).step_by(2) {
                    let face = x.get(k);
                    let same =
                        |&j: &usize| tc.m.entails(face, y.get(j)) && tc.m.entails(y.get(j), face);
                    if let Some(j) = (0..y.len()).step_by(2).find(same) {
                        all.push([x.get(k + 1), y.get(j + 1)].map(|u| tc.m.app(u, Val::STAR)));
                    }
                }
                return each(tc, all, d + n, firm);
            }
            (View::RecTy(_, x), View::RecTy(_, y)) if x.len() == y.len() => {
                let (mut all, mut earlier) = (Vec::new(), Vec::new());
                for (k, d) in (0..x.len()).zip(d..) {
                    all.push([a, b].map(|it| tc.m.entry_type(it, FIELDS, k, |_, j| earlier[j])));
                    earlier.push(tc.m.var(d as usize, all[k][0]));
                }
                return each(tc, all, d + x.len() as u32, firm);
            }
            (View::Lam(Binder::Term, _), _) | (_, View::Lam(Binder::Term, _))
                if [a, b].iter().all(|it| it.tag() == Tag::Lam || it.stuck()) =>
            {
                // (beneath a term that drops its argument the two may have different types)
                if ![a, b].into_iter().all(|it| takes_a_term(tc, it)) {
                    return;
                }
                let x = tc.m.var(d as usize, Val::NONE);
                let bodies = [a, b].map(|it| tc.m.app(it, x));
                return each(tc, vec![bodies], d + 1, firm);
            }
            (View::ExtLam(_), View::ExtLam(_)) => {
                let bodies = [a, b].map(|it| tc.m.ext_at(it, &[Val::dim(d)]));
                return each(tc, vec![bodies], d + 1, firm);
            }
            (View::Rec(labels, _), _) | (_, View::Rec(labels, _)) if a.stuck() || b.stuck() => {
                let labels = tc.m.terms.labels(labels).iter();
                labels.map(|&l| [a, b].map(|it| tc.m.proj(it, l))).collect()
            }
            _ if a.stuck() || b.stuck() => {
                let head = tc.m.stuck_head(if a.stuck() { a } else { b });
                out.tied.extend(self.number(tc, head).filter(|_| firm));
                return;
            }
            _ => match [a, b].map(|it| tc.m.as_con(it)) {
                [Some((c, x)), Some((e, y))] if c == e => {
                    x.iter().zip(y.iter()).map(|(x, y)| [x, y]).collect()
                }
                _ => return,
            },
        };
        each(tc, pairs, d, firm)
    }
}

/// Of a function or a stuck value: what it is applied to is no dimension, face or hypothesis.
fn takes_a_term(tc: &mut Tc, f: Val) -> bool {
    let ty = match tc.m.view(f) {
        View::Lam(binder, _) => return binder == Binder::Term,
        _ if f.stuck() => tc.m.type_of(f),
        _ if tc.m.has_lenv(f) && !tc.m.is_closure(f) => {
            let (ty, args) = tc.m.function(f);
            tc.m.along(ty, args, false)
        }
        _ => return tc.m.kind(f) == Kind::Cases,
    };
    let dom = tc.m.along(ty, Run::EMPTY, true);
    let dom = tc.m.force(dom);
    !matches!(
        tc.m.view(dom),
        View::Interval | View::CofSort | View::ProofSort(_)
    )
}

/// Steps to the next ascending choice of as many numbers below `n`; false after the last.
fn next_choice(chosen: &mut [usize], n: usize) -> bool {
    let size = chosen.len();
    let Some(k) = (0..size).rfind(|&k| chosen[k] < n - size + k) else {
        return false;
    };
    let first = chosen[k] + 1;
    (chosen[k..].iter_mut().zip(first..)).for_each(|(it, to)| *it = to);
    true
}
