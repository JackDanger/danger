// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a statement speaks of, and where a premise leads from its goal: the one question by which the search ends.

use crate::matcher::Frame;
use crate::tc::Tc;
use antt_values::data::spine;
use antt_values::{Cx, DataId, Level, Node, Set, Tag, Tm, Val, View};

/// What `level_of` says of `Discrete T`. As for the levels 1 and 2, its lemma on retracts stands one place below.
pub const DECIDED: u32 = 4;

/// A statement, read under its binders and beneath its plain paths.
pub struct Read {
    pub cx: Cx,
    binds: Vec<Val>,
    /// what stands beneath the paths, and their ends; or, if it is no path, its arguments, or itself if it has none
    pub subjects: Vec<Val>,
    /// the statement, if it is no path
    pub itself: Option<Val>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Leads {
    /// to less than the goal speaks of
    Down,
    /// so too, but it binds a path's end in the place of what it drops
    Anew,
    /// to another statement about just the same
    Across,
    Aside,
}

/// What a goal speaks of, in head form, each with its depth; and the highest level at its head.
pub type Wholes = (Vec<(Tm, u32)>, Option<Level>);

/// What a statement says of a type's level.
pub trait Leading {
    fn dec(&mut self) -> Option<(DataId, u32)>;
    fn decided(&mut self, ty: Val) -> Option<Val>;
    fn decides_a_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)>;
    fn a_plain_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)>;
    fn level_of(&mut self, cx: Cx, goal: Val) -> Option<(Val, u32)>;
    fn level_under(&mut self, cx: Cx, ty: Val, own: usize) -> Option<(Val, u32)>;
    fn is_bare(&mut self, cx: Cx, ty: Val) -> bool;
    fn statement(&mut self, cx: Cx, ty: Val, decisions: bool) -> Read;
    fn spelled(&mut self, cx: Cx, v: Val, whole: bool) -> Tm;
    fn may_compute(&mut self, t: Tm) -> bool;
    fn is_a_part(&mut self, _: (Tm, u32), _: (Tm, u32), base: u32) -> Option<bool>;
    fn levels_at_the_head(&mut self, its: &Read) -> Option<Vec<Level>>;
    fn wholes(&mut self, cx: Cx, goal: Val, normal: bool) -> Wholes;
    fn bound_by_a_level(&mut self, cx: Cx, ty: Val, all: usize) -> u32;
    fn leads(&mut self, cx: Cx, _: (&Wholes, Option<Tm>), premise: Val, normal: bool) -> Leads;
}

impl Leading for Tc<'_, '_> {
    fn dec(&mut self) -> Option<(DataId, u32)> {
        Some(self.sort_id(self.looks.prim()?.dec))
    }

    /// `P`, if the type is `Dec P`.
    fn decided(&mut self, ty: Val) -> Option<Val> {
        let ty = self.m.force(ty);
        match self.m.view(ty) {
            View::Data(d, sort, _, args) if self.dec() == Some((d, sort)) => Some(args.get(0)),
            _ => None,
        }
    }

    fn decides_a_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)> {
        let path = self.decided(ty)?;
        self.a_plain_path(cx, path)
    }

    /// The ends of a path over a line of types that does not vary.
    fn a_plain_path(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val, Val)> {
        let (ends, m) = (self.ends(ty)?, &mut *self.m);
        let (path, i) = (m.force(ty), m.run_of(&[Val::dim(cx.depth)]));
        let at_i = m.family(path, i);
        m.conv_ty(cx.depth as usize + 1, at_i, ends.2)
            .then_some(ends)
    }

    /// `T`, and 1 if the goal computes to `IsProp T`, 2 if to `IsSet T`, `DECIDED` if to `Discrete T`.
    fn level_of(&mut self, cx: Cx, goal: Val) -> Option<(Val, u32)> {
        self.m.meter.probe();
        let (ty, pi) = self.term_pi(goal)?;
        let (cx, x) = self.m.assume(cx, ty);
        let rest = self.m.pi_cod(pi, x);
        let (again, pi) = self.term_pi(rest)?;
        let (cx, y) = self.m.assume(cx, again);
        let rest = self.m.pi_cod(pi, y);
        let rest = self.m.force(rest);
        let (path, level) = match self.m.view(rest) {
            View::Ext(..) => (rest, 1),
            View::Pi(..) => (self.level_of(cx, rest).filter(|it| it.1 == 1)?.0, 2),
            _ => (self.decided(rest)?, DECIDED),
        };
        let ((a, b, at), m, depth) = (
            self.a_plain_path(cx, path)?,
            &mut *self.m,
            cx.depth as usize,
        );
        (m.conv_ty(depth, ty, again)
            && m.conv_ty(depth, ty, at)
            && m.conv(depth, ty, a, x)
            && m.conv(depth, ty, b, y))
        .then_some((ty, level))
    }

    /// The level that the type says under all but its last `own` binders.
    fn level_under(&mut self, cx: Cx, ty: Val, own: usize) -> Option<(Val, u32)> {
        let outer = self
            .open_some(ty, &[], usize::MAX)
            .0
            .len()
            .checked_sub(own)?;
        let last = self.open_some(ty, &[], outer).1;
        self.level_of(cx, last)
    }

    /// The type binds nothing but a level's own arguments.
    fn is_bare(&mut self, cx: Cx, ty: Val) -> bool {
        self.m.force(ty).tag() != Tag::Pi || self.level_of(cx, ty).is_some()
    }

    /// `decisions`: a path that is decided speaks of what the path speaks of.
    fn statement(&mut self, mut cx: Cx, mut ty: Val, decisions: bool) -> Read {
        let (mut binds, mut subjects) = (Vec::new(), Vec::new());
        while let Some((dom, pi)) = self.term_pi(ty) {
            let x;
            (cx, x) = self.m.assume(cx, dom);
            ty = self.m.pi_cod(pi, x);
            binds.push(dom);
        }
        if let Some(path) = self
            .decided(ty)
            .filter(|&path| decisions && self.a_plain_path(cx, path).is_some())
        {
            ty = path;
        }
        while let Some((a, b, at)) = self.a_plain_path(cx, ty) {
            subjects.extend([a, b]);
            ty = at;
        }
        let itself = subjects.is_empty().then_some(ty);
        if itself.is_some() {
            let head = self.m.force(ty);
            subjects.extend(self.constant(head).iter().flat_map(|it| it.1.iter()));
            subjects.extend(
                self.spine(head)
                    .iter()
                    .filter(|it| it.frames.iter().all(|f| matches!(f, Frame::App(_))))
                    .flat_map(|it| it.arguments()),
            );
        }
        if itself.is_none() || subjects.is_empty() {
            subjects.push(ty);
        }
        Read {
            cx,
            binds,
            subjects,
            itself,
        }
    }

    /// With binders unnamed; `whole`: in normal form.
    fn spelled(&mut self, cx: Cx, v: Val, whole: bool) -> Tm {
        self.normal(cx, v, Val::NONE, whole)
            .unwrap_or_else(|| self.m.quote(cx, v))
    }

    /// A call of a definition that unfolds here, or what takes such a call apart, may drop what it holds.
    fn may_compute(&mut self, mut t: Tm) -> bool {
        loop {
            let (head, args) = spine(self.m.terms, t);
            t = match self.m.node(head) {
                Node::Def(..) => {
                    let v = self.m.eval_in(self.cx.env, head);
                    return !self.m.force(v).stuck();
                }
                Node::Blank(_) => return true,
                Node::Proj(of, _) | Node::OutS(of) | Node::ExtApp(of, _) => of,
                Node::Elim(.., shared, indices)
                    if let Some(&on) = args.get((shared + indices) as usize) =>
                {
                    on
                }
                _ => return false,
            };
        }
    }

    /// Whether `all` is written in `whole`, and if so whether it is all of it. A variable from `base` on stands for any binder above the place, and `all` may be a
    /// part applied to such variables. Nothing is looked for inside a call that may compute.
    fn is_a_part(
        &mut self,
        (whole, its_depth): (Tm, u32),
        (all, depth): (Tm, u32),
        base: u32,
    ) -> Option<bool> {
        let (terms, mut q) = (self.m.terms, all);
        let level = |x: u32, above: u32, depth: u32| {
            x.checked_sub(above)
                .map(|x| depth - 1 - x)
                .filter(|&l| l < base)
        };
        loop {
            let (mut places, mut seen) = (vec![(whole, 0, true)], Set::default());
            while let Some((place, above, mut alike)) = places.pop() {
                if !seen.insert((place, above, alike)) {
                    continue;
                }
                let (mut pairs, mut compared) = (vec![(place, q, 0)], Set::default());
                while alike && let Some((a, b, own)) = pairs.pop() {
                    self.m.tick();
                    alike = match (terms.var(a), terms.var(b)) {
                        (Some(x), Some(y)) if x < own || y < own => x == y,
                        (Some(x), Some(y)) => {
                            level(x - own, above, its_depth) == level(y - own, 0, depth)
                        }
                        _ => crate::written::same_node(self, a, b),
                    };
                    if alike && compared.insert((a, b, own)) {
                        pairs.extend(
                            terms
                                .kids(a)
                                .zip(terms.children(b))
                                .map(|((a, under), &b)| (a, b, own + under)),
                        );
                    }
                }
                if alike {
                    return Some(place == whole && q == all);
                }
                let applied = terms.app(place).map(|it| it.0);
                if applied.is_none() || !self.may_compute(place) {
                    let had = places.len();
                    places.extend(
                        terms
                            .kids(place)
                            .map(|(part, under)| (part, above + under, Some(part) != applied)),
                    );
                    places[had..].reverse();
                }
            }
            let (f, [before @ .., last]) = terms.app(q)? else {
                return None;
            };
            terms.var(*last).filter(|&x| level(x, 0, depth).is_none())?;
            q = self.app(f, before);
        }
    }

    /// None: it applies neither a constant nor a variable.
    fn levels_at_the_head(&mut self, its: &Read) -> Option<Vec<Level>> {
        let Some(itself) = its.itself else {
            return Some(Vec::new());
        };
        let itself = self.m.force(itself);
        let head = self.head_of(itself);
        match self.m.view(head) {
            View::Var(_) => return Some(Vec::new()),
            View::Rigid(..) => {}
            _ => _ = self.constant(head)?,
        }
        let levels = self.m.levels_at(head);
        Some(self.m.terms.levels(levels).to_vec())
    }

    fn wholes(&mut self, cx: Cx, goal: Val, normal: bool) -> Wholes {
        let its = self.statement(cx, goal, true);
        let highest = self
            .levels_at_the_head(&its)
            .unwrap_or_default()
            .into_iter()
            .reduce(|a, b| self.m.level_max(a, b));
        let terms = self.m.terms;
        let whole = |&it: &Val| {
            let head = self.m.force(it);
            (self.spelled(its.cx, head, normal), its.cx.depth)
        };
        (
            its.subjects
                .iter()
                .map(whole)
                .filter(|it| {
                    terms
                        .var(it.0)
                        .is_none_or(|x| x as usize >= its.binds.len())
                })
                .collect(),
            highest,
        )
    }

    /// How many of the last of the `all` variables that the type binds are a level's own.
    fn bound_by_a_level(&mut self, cx: Cx, ty: Val, all: usize) -> u32 {
        [4, 2]
            .into_iter()
            .find(|&own| own <= all && self.level_under(cx, ty, own).is_some())
            .unwrap_or(0) as u32
    }

    /// `pairs`: what stands for a record among the wholes, if the rule carries a statement along a retract.
    fn leads(
        &mut self,
        cx: Cx,
        ((wholes, highest), pairs): (&Wholes, Option<Tm>),
        premise: Val,
        normal: bool,
    ) -> Leads {
        let (base, its) = (cx.depth, self.statement(cx, premise, true));
        let depth = its.cx.depth;
        let pairs = pairs
            .map(|it| self.m.eval_in(cx.env, it))
            .map(|it| (self.spelled(cx, it, normal), base));
        let all = [&wholes[..], pairs.as_slice()].concat();
        // for each of them, whether it is a part, as written or else in head form
        let part = |tc: &mut Self, it: Val| {
            [it, tc.m.force(it)].into_iter().find_map(|it| {
                let it = (tc.spelled(its.cx, it, normal), depth);
                let of = Vec::from_iter(all.iter().map(|&whole| tc.is_a_part(whole, it, base)));
                of.iter().any(Option::is_some).then_some(of)
            })
        };
        let (mut found, mut binds_one, mut anew, mut last) = (Vec::new(), false, false, None);
        for &it in &its.subjects {
            let written = self.spelled(its.cx, it, normal);
            match self.m.terms.var(written).filter(|&x| depth - 1 - x >= base) {
                Some(x) => {
                    binds_one |= its.itself.is_some();
                    anew |= !binds_one
                        && x >= *last.get_or_insert_with(|| {
                            self.bound_by_a_level(cx, premise, its.binds.len())
                        });
                }
                None => found.push(part(self, it)),
            }
        }
        let found = found
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .filter(|it| !it.is_empty());
        let Some(found) = found.or_else(|| Some(vec![part(self, its.itself?)?])) else {
            return Leads::Aside;
        };
        let (mut kept, mut rest) = (vec![false; wholes.len()], Vec::new());
        for of in found {
            match (0..kept.len()).find(|&n| of[n] == Some(true) && !kept[n]) {
                Some(n) => kept[n] = true,
                None => rest.push(of),
            }
        }
        // a variable that the premise binds, and the pairs, stand for something only where nothing is kept
        let none_kept = !kept.contains(&true);
        let left = |n: usize| kept.get(n).map_or(none_kept, |kept| !kept);
        let below = |of: &Vec<Option<bool>>| {
            (0..all.len()).any(|n| left(n) && of[n].is_some_and(|all| !all || n == wholes.len()))
        };
        let less = kept.contains(&false) && rest.iter().all(below) && (none_kept || !binds_one);
        if less {
            let brings = its
                .binds
                .iter()
                .any(|&ty| self.m.force(ty).tag() == Tag::Pi && part(self, ty).is_none());
            return if brings {
                Leads::Aside
            } else if anew && !none_kept {
                Leads::Anew
            } else {
                Leads::Down
            };
        }
        let itself = matches!((&its.subjects[..], its.itself), ([a], Some(b)) if *a == b);
        let no_higher = |tc: &mut Self| {
            tc.levels_at_the_head(&its).is_some_and(|all| {
                all.iter()
                    .all(|&l| highest.is_none_or(|most| tc.m.terms.fits_in(l, most)))
            })
        };
        let across = rest.is_empty()
            && !binds_one
            && self.is_bare(cx, premise)
            && (itself || no_higher(self));
        if across { Leads::Across } else { Leads::Aside }
    }
}
