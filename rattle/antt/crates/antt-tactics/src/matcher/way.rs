// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unfoldings of a value.

use super::Way;
use crate::tc::{Tc, UNITS};
use antt_values::{DefId, Kind, Map, Tag, Val};
use std::rc::Rc;

/// What this file keeps for a call.
#[derive(Default)]
pub(super) struct Kept {
    /// the ways from values, as far as they have been followed, each with [`Tc::moves_in`] at its making
    ways: Map<Val, (Rc<Way>, u32)>,
}

/// The steps after which a value is computed outright.
const LONG: u64 = 2_000;

impl Way {
    fn new() -> Way {
        Way {
            calls: Vec::new(),
            over: vec![(Val::NONE, 0, 0)],
            kept: 1,
            end: None,
            by_name: Default::default(),
        }
    }

    /// The definition of call `k`, and its number of frames, arguments included.
    pub(super) fn name(&self, tc: &Tc, k: usize) -> (u32, usize) {
        let (call, at) = self.calls[k];
        (tc.m.aux(call), tc.m.parts(call).len() - 1 + self.over[at].2)
    }
}

impl Tc<'_, '_> {
    /// Computes until the value is a head form or has a folded call at its head.
    pub fn fold(&mut self, v: Val) -> Val {
        let mut v = self.m.open(v);
        while v.waits() && self.head_of(v).tag() != Tag::Call {
            v = self.m.step(v);
            v = self.m.open(v);
        }
        v
    }

    /// One unfolding of a folded call, then [`Tc::fold`]. A sealed constant and the definition that holds its body count as one call.
    pub fn unfolding(&mut self, v: Val) -> Val {
        if !v.waits() {
            return v;
        }
        let by_steps = self.within(LONG, |tc| {
            let holder = tc.called(v).and_then(|d| tc.holder(d));
            let mut next = v;
            loop {
                next = tc.m.step(next);
                next = tc.fold(next);
                if holder.is_none() || tc.called(next) != holder {
                    return next;
                }
            }
        });
        by_steps.unwrap_or_else(|| self.m.force(v))
    }

    /// Extends the way from `v`, which stands under the frame `over` and those outside it. At a call: pushes it, sets `kept` to the length of `over`, and gives
    /// `None`. Else gives the head form of the whole. `of` is a value equal to `v` from which the machine may compute afresh if stepping runs long.
    pub fn down(&mut self, way: &mut Way, (v, of): (Val, Val), over: usize) -> Option<Val> {
        let (mut v, mut at) = (v, over);
        let (began, mut long) = (self.steps(), LONG);
        loop {
            if self.steps() - began > long {
                // (each run has four times the work that went before, so all of them cost a small multiple of the one that serves)
                long *= 4;
                if let Some(form) = self.m.force_directly(of, self.more(long) * UNITS) {
                    way.over.truncate(way.kept);
                    (v, at) = (form, over);
                }
            }
            self.m.tick();
            v = self.m.open(v);
            if v.tag() == Tag::Call {
                way.calls.push((v, at));
                way.kept = way.over.len();
                return None;
            }
            // (once stepping has run long, the calls inside what is eliminated are passed over, if the elimination fires)
            let fires = long > LONG && v.waits() && self.m.kind(v) == Kind::Elim;
            let on = fires.then(|| self.m.force(self.m.part(v, 0)));
            if let Some(on) = on.filter(|it| !it.stuck()) {
                v = self.m.replay(v, on);
            } else if v.waits() && self.is_a_frame(v) {
                let own = match self.m.kind(v) {
                    Kind::App => self.m.parts(v).len() - 1,
                    _ => 1,
                };
                way.over.push((v, at, way.over[at].2 + own));
                (v, at) = (self.m.part(v, 0), way.over.len() - 1);
            } else if v.waits() {
                v = self.m.step(v);
            } else if at == 0 {
                return Some(v);
            } else {
                let (frame, outside, _) = way.over[at];
                way.over.truncate(at.max(way.kept));
                (v, at) = (self.m.replay(frame, v), outside);
            }
        }
    }

    /// Follows the way to its next call, which is not the holder of the last, or to its end.
    fn past_the_last_call(&mut self, way: &mut Way) {
        let (mut call, mut at) = *way.calls.last().expect("a call");
        let holder = self.holder(DefId(self.m.aux(call)));
        loop {
            let next = self.m.step(call);
            way.end = self.down(way, (next, call), at);
            let came_to = way.calls.last().map(|it| DefId(self.m.aux(it.0)));
            if way.end.is_some() || came_to != holder {
                return;
            }
            (call, at) = way.calls.pop().expect("a call");
        }
    }

    /// The way from `v`, followed until it has `calls` calls or its end; with 0, as far as it is known, and at least to the first call.
    /// Steps are paid once for each value. A sealed constant's holder is left out.
    pub fn way(&mut self, v: Val, calls: usize) -> Rc<Way> {
        let now = self.moves_in(v);
        let known = self.matcher.ways.ways.get(&v).filter(|it| it.1 == now);
        if let Some((way, _)) = known.filter(|it| it.0.end.is_some() || it.0.calls.len() >= calls) {
            return way.clone();
        }
        // (taken out while it grows: if the work is broken off, nothing is left that is half made)
        let known = self.matcher.ways.ways.remove(&v).filter(|it| it.1 == now);
        let mut way = known.map_or_else(Way::new, |it| Rc::unwrap_or_clone(it.0));
        let had = (way.calls.len(), way.over.len());
        if way.calls.is_empty() {
            way.end = self.down(&mut way, (v, v), 0);
        }
        while way.end.is_none() && way.calls.len() < calls {
            self.past_the_last_call(&mut way);
        }
        let more = size_of_val(&way.calls[had.0..])
            + size_of_val(way.over.get(had.1..).unwrap_or_default());
        self.m
            .holds_beside(more + if had.0 == 0 { size_of::<Way>() } else { 0 });
        let way = Rc::new(way);
        self.matcher.ways.ways.insert(v, (way.clone(), now));
        way
    }

    /// Call number `k` with the frames that wait for it put back.
    pub fn whole_at(&mut self, way: &Way, k: usize) -> Val {
        let (mut v, mut at) = way.calls[k];
        while at != 0 {
            let (frame, outside, _) = way.over[at];
            self.m.tick();
            (v, at) = (self.m.replay(frame, v), outside);
        }
        v
    }
}
