// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call in the pattern, held against the calls through which the place unfolds.

use super::Way;
use super::fit::{At, Fit, Mark};
use crate::calls::Made;
use crate::tc::Tc;
use antt_values::{Cx, DefId, Machine, Tag, Val, View};
use std::mem::replace;
use std::rc::Rc;

/// The steps in which a place has to compute, for a fit at what has fired.
const TO_COMPUTE: u64 = 100_000;

/// The calls of a whole way, in the order of their names.
fn by_name(tc: &mut Tc, way: &Way) -> Vec<(u32, usize, usize)> {
    let each = |j| (way.name(tc, j), j);
    let mut all = Vec::from_iter((0..way.calls.len()).map(each).map(|((d, n), j)| (d, n, j)));
    all.sort_unstable();
    tc.m.holds_beside(size_of_val(&all[..]));
    all
}

/// The first call of the place, from number `j` on, that has this definition, and this number of frames if one is given. The place is unfolded no further.
fn like(
    tc: &mut Tc,
    (d, n): (u32, Option<usize>),
    t: Val,
    mut j: usize,
) -> Option<(Rc<Way>, usize)> {
    let is = |it: (u32, usize)| it.0 == d && n.is_none_or(|n| n == it.1);
    loop {
        let its = tc.way(t, j + 1);
        if its.end.is_some() {
            let by_name = its.by_name.get_or_init(|| by_name(tc, &its));
            let from = by_name.partition_point(|&it| it < (d, n.unwrap_or(0), j));
            let &(d, n, j) = by_name.get(from)?;
            return is((d, n)).then_some((its, j));
        }
        if is(its.name(tc, j)) {
            return Some((its, j));
        }
        j += 1;
    }
}

/// Of a whole way that is much longer than the place's: the calls, in order, whose definitions the place passes through too or that are local.
/// At the others there is nothing to do, and a walk over them would be paid by no step.
fn shared(tc: &mut Tc, ours: &Way, t: Val) -> Option<Vec<usize>> {
    let its = tc.way(t, 0);
    let few = its.calls.len() + tc.locals.len();
    (ours.end.is_some() && its.end.is_some() && ours.calls.len() > 4 * few).then_some(())?;
    let by_name = ours.by_name.get_or_init(|| by_name(tc, ours));
    let mut defs = Vec::from_iter(its.calls.iter().map(|it| tc.m.aux(it.0)));
    defs.extend(tc.locals.iter().map(|it| it.0));
    defs.sort_unstable();
    defs.dedup();
    let from = |d| by_name.partition_point(|it| it.0 < d);
    let named = defs.iter().flat_map(|&d| &by_name[from(d)..from(d + 1)]);
    let mut all = Vec::from_iter(named.map(|it| it.2));
    all.sort_unstable();
    Some(all)
}

impl Fit<'_> {
    /// The pattern has a folded call at its head. Pairs of calls rank by the pattern's stage, then by the place's, and head forms come last.
    /// By normal forms no pair is read. Where a clause has fired, the fit is set aside for a late match from the next stage.
    pub fn calls(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
        if self.vars.sides {
            return self.as_written(tc, cx, p, t);
        }
        let (mut k, mut ahead, fired) = (0, None, self.fired);
        let ours = loop {
            let ours = tc.way(p, k + 1);
            // (the first unfolding of a match is mostly the last, and costs less than a look at the results)
            let by_results = k > 0 && replace(&mut self.has_unfolded, true);
            if k >= ours.calls.len() {
                break ours;
            }
            let (mark, mut j, mut known) = (self.mark(), 0, None);
            let whole = |tc: &mut Tc, v, way: &Way, k| if k == 0 { v } else { tc.whole_at(way, k) };
            let mut stage = |tc: &mut Tc| *known.get_or_insert_with(|| whole(tc, p, &ours, k));
            let (is_a_stage, (d, n)) = (self.is_a_stage(tc, ours.calls[k].0), ours.name(tc, k));
            if by_results
                && is_a_stage
                && like(tc, (d, None), t, 0).is_some()
                && let Some(fit) = self.results_fit(tc, cx, p, t)
                && let stage = fit.then(|| stage(tc))
                && stage.is_none_or(|it| self.is_plainly_closed(tc, it))
            {
                return fit;
            }
            while is_a_stage && let Some((its, next)) = like(tc, (d, Some(n)), t, j) {
                let both = (!self.b.by_normal_forms).then(|| (stage(tc), whole(tc, t, &its, next)));
                if both.is_some_and(|both| self.pair(tc, cx, both)) {
                    let has_fired = !self.b.in_a_type && self.has_fired(tc, mark);
                    if !fired.is_some_and(|it| has_fired && it.asked() && computes(tc, t)) {
                        return true;
                    }
                    self.back_to(mark);
                    let (next, late) = (stage(tc), replace(&mut self.b.late, true));
                    let next = tc.unfolding(next);
                    let yes = self.fit(tc, cx, (next, t), at);
                    self.b.late = late;
                    return yes;
                }
                if self.is_over(tc) {
                    return false;
                }
                if both.is_none() && its.end.is_some() {
                    break;
                }
                j = next + 1;
            }
            if is_a_stage {
                self.followed = t;
            }
            k += 1;
            if k == 2 && is_a_stage {
                ahead = shared(tc, &ours, t);
            }
            if let Some(ahead) = &ahead {
                let next = ahead.get(ahead.partition_point(|&it| it < k));
                k = next.copied().unwrap_or(ours.calls.len());
            }
        };
        let end = ours.end.expect("the end of a way");
        let around = self.came_by.replace(ours);
        let yes = self.fit(tc, cx, (end, t), at);
        self.came_by = around;
        yes
    }

    /// Of the declaration's own definitions only `where` functions are stages, unless the caller has them unfolded.
    fn is_a_stage(&mut self, tc: &mut Tc, call: Val) -> bool {
        let d = DefId(tc.m.aux(call));
        if !tc.locals.contains(&d) {
            return true;
        }
        let is = tc.made(d) == Made::Where;
        self.b.opens_wheres.1 |= is;
        is && !self.b.opens_wheres.0
    }

    /// Between two sides a call fits the same call alone.
    pub fn as_written(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        let named = |tc: &mut Tc, v| match tc.spine(v).map(|it| tc.m.view(it.head))? {
            View::Call(d, ..) | View::Rigid(d, ..) => Some(d),
            _ => None,
        };
        let its = tc.called(t).or_else(|| named(tc, t));
        named(tc, p) == its && self.arguments(tc, cx, p, t)
    }

    /// The levels and frames of two calls of one definition.
    fn arguments(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        let (Some(p), Some(t)) = (tc.spine(p), tc.spine(t)) else {
            return false;
        };
        p.frames.len() == t.frames.len()
            && self.levels(tc, p.head, t.head)
            && self.frames(tc, cx, (&p, 0), (&t, 0))
    }

    /// The same. If they do not fit, their notes are taken back, and so is a miss.
    fn pair(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val)) -> bool {
        let (mark, missed) = (self.mark(), self.b.missed.projected);
        let yes = self.arguments(tc, cx, p, t);
        if !yes {
            self.b.missed.projected = missed;
            self.back_to(mark);
        }
        yes
    }

    /// One of the notes since the mark is a constructor with fields.
    fn has_fired(&mut self, tc: &mut Tc, mark: Mark) -> bool {
        (mark.terms..self.b.terms.len()).any(|k| tc.has_fields(self.b.terms[k].1))
    }

    /// If both compute to results without parts, at a type without η, whether these fit. That decides: the stages that are left are paired only for their notes.
    fn results_fit(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> Option<bool> {
        let its = tc.m.force(t);
        self.has_no_parts(tc, its).then_some(())?;
        let ours = tc.m.force(p);
        self.has_no_parts(tc, ours).then_some(())?;
        (!its.stuck() || tc.has_no_eta(its)).then_some(())?;
        Some(self.fit(tc, cx, (ours, its), At::Unknown))
    }

    /// A literal, a bare constructor, or a variable or field of one.
    fn has_no_parts(&self, tc: &mut Tc, v: Val) -> bool {
        let mut head = v;
        while let View::Proj(..) = tc.m.view(head) {
            head = tc.m.below(head);
        }
        let sought = |key| self.vars.of(key).is_some();
        match head.tag() {
            Tag::Var => !tc.key_of(head).is_some_and(sought),
            tag => tag == Tag::Con0 || Machine::is_literal(v),
        }
    }
}

/// Within the steps that a fit at what has fired may take.
fn computes(tc: &mut Tc, t: Val) -> bool {
    tc.within(TO_COMPUTE, |tc| tc.m.force(t)).is_some()
}
