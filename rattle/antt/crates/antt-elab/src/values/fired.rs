// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Once a clause of a function has been taken, its recursive call is the eliminator's hypothesis, and a match that is left over is a stuck eliminator. Neither has a name, and written out a
//! hypothesis can double with each constructor. So a reading that leaves definitions folded writes such a hypothesis as the function's call, if it is still a function, and so a stuck
//! eliminator whose cases name one.

use super::calls::{Clause, is_app};
use super::read::{At, Frame, How, Q, Reader, Spine, Unfolding, Within};
use antt_terms::syntax::{Tm, TmId};
use antt_text::readback::{ArgumentFrom, CallsTold};
use antt_values::{Binder, Kind, Node, Tag, Val, View};
use std::cell::Cell;

/// One reading with [`CallsTold`].
pub(crate) struct FiredCalls<'a> {
    told: &'a CallsTold,
    /// how many steps the reading may take from its first such call on: a call can hold what computing the cases drops, and so be far larger than they are
    room: u64,
    /// the count of steps at which that room ends; `None`: no call has been begun
    pub(super) until: Cell<Option<u64>>,
}

/// [`FiredCalls::room`] in the first round.
const ROOM_FOR_CALLS: u64 = 1024;

impl Reader<'_, '_> {
    /// `v` read with [`FiredCalls`], if `unf` leaves definitions folded; and whether a call was begun. Either tree can be exponentially larger than the other, so they take turns: the plain
    /// one gets as many steps as the other has just taken, and that gets four times the room next. A graph takes no turns.
    #[expect(
        clippy::disallowed_methods,
        reason = "a value that holds a function's eliminator has come of its body, which is listed as read"
    )]
    pub(crate) fn with_calls(&mut self, q: Q, at: &At<'_>, v: Val, unf: How<'_>) -> (TmId, bool) {
        let told = (self.g.items().carried()).filter(|_| unf.unfolding == Unfolding::Nothing);
        let Some(told) = told.and_then(|it| it.downcast_ref()) else {
            return (self.quote_at_how(q, at, v, unf), false);
        };
        let mut room = unf.written.map_or(ROOM_FOR_CALLS, |_| u64::MAX);
        loop {
            let (until, began) = (Cell::default(), self.steps());
            let calls = FiredCalls { told, room, until };
            let within = Within {
                fired: Some(&calls),
                ..Within::room(u64::MAX)
            };
            let read = self.quote_at_how(
                q,
                at,
                v,
                How {
                    within: Some(&within),
                    ..unf
                },
            );
            if self.steps() > q.until || calls.until.get().is_none_or(|it| self.steps() <= it) {
                return (read, calls.until.get().is_some());
            }
            let bounded = q.within(2 * self.steps() - began);
            let read = self.quote_at_how(bounded, at, v, unf);
            if self.steps() > q.until || self.steps() <= bounded.until {
                return (read, false);
            }
            room = room.saturating_mul(4);
        }
    }

    fn is_a_constructor(&self, v: Val) -> bool {
        let v = self.as_computed(v, drop);
        matches!(v.tag(), Tag::Con | Tag::Con0) || self.is_a_literal(v)
    }

    /// The call that `v` is, if it is a hypothesis `h` at a constructor that is still a function, or `λ x̄. h ā x̄` where `ā` names none of `x̄`.
    #[inline(never)]
    pub(super) fn hypothesis_as_a_call(&mut self, q: Q, mut v: Val, unf: How<'_>) -> Option<TmId> {
        let mut given = Vec::new();
        if let View::Lam(Binder::Term, mut t) = self.m.view(v) {
            let (mut binders, at) = (1, self.m.scope_of(v));
            while let Node::Lam(Binder::Term, under) = self.m.node(t) {
                (t, binders) = (under, binders + 1);
            }
            let (f, args) = self.m.terms.app(t)?;
            let (own, bound) = args.split_at(args.len().checked_sub(binders as usize)?);
            let in_turn = |(&x, k)| self.m.terms.var(x) == Some(k);
            bound.iter().rev().zip(0..).all(in_turn).then_some(())?;
            (own.iter().all(|&a| !self.m.terms.mentions(a, 0, binders))).then_some(())?;
            v = self
                .m
                .at_index(at, self.m.terms.var(f)?.checked_sub(binders)?);
            // (anything can stand in for those)
            let anything = vec![Val::STAR; binders as usize];
            given.extend(own.iter().map(|&a| self.m.later_with(at, &anything, a)));
        }
        let waits = v.tag() == Tag::Flex && self.m.kind(v) == Kind::Elim;
        let on = waits
            .then(|| self.m.part(v, 0))
            .filter(|&on| self.is_a_constructor(on))?;
        let (call, _) = self.eliminator_as_a_call(q, (v, Err(on)), None, unf)?;
        let apply = |call, a| self.ts.add(Tm::App(call, self.quote_how(q, a, unf)));
        Some(given.into_iter().fold(call, apply))
    }

    /// The call that the eliminator of `frame` is; `on`: what it eliminates, read or to be read. `after`: the spine that it stands in, and the frame at which its later arguments begin;
    /// the second result counts those. Without: the call without its later arguments, if the function takes those last.
    #[inline(never)]
    pub(super) fn eliminator_as_a_call(
        &mut self,
        q: Q,
        (frame, on): (Val, Result<TmId, Val>),
        after: Option<(&Spine, usize)>,
        unf: How<'_>,
    ) -> Option<(TmId, usize)> {
        let calls = unf.within?.fired?;
        let (motive, body, around) = self.motive_of(frame)?;
        #[expect(clippy::disallowed_methods, reason = "as above")]
        let of = (calls.told.0)(self.ts, self.g.items(), (body.0, Some(body.1)))
            .filter(|it| it.env == around)?;
        let takes = of.after as usize;
        let given = match after {
            Some((s, from)) => {
                let told = |j| of.args.contains(&ArgumentFrom::After(j));
                let applied = s.frames.get(from..from + takes)?.iter().all(is_app);
                (applied && (0..of.after).all(told)).then_some(of.args.len())?
            }
            None => {
                let given = of.args.len().checked_sub(takes)?;
                let mut last = of.args[given..].iter().zip(0..);
                (takes > 0 && last.all(|(a, j)| *a == ArgumentFrom::After(j))).then_some(given)?
            }
        };
        // What each hypothesis is at. (Under a case's own binders it is a variable, which may stand for anything: there the eliminator is no call.)
        let at = |&(hypothesis, field): &(u32, u32)| {
            let [it, field] = [hypothesis, field].map(|level| self.held(motive, level));
            (self.m.kind_of(it) == Some(Kind::Elim) && self.m.part(it, 0) == field).then_some(field)
        };
        let at: Vec<Val> = of.recurses_on.iter().map(at).collect::<Option<_>>()?;
        if after.is_some() && !at.iter().any(|&at| self.is_a_constructor(at)) {
            return None;
        }
        let until = self.steps().saturating_add(calls.room);
        calls.until.update(|had| had.or(Some(until)));
        let mut args = Vec::new();
        for from in &of.args[..given] {
            let u = match (*from, after) {
                (ArgumentFrom::Env(level), _) => self.quote_how(q, self.held(motive, level), unf),
                (ArgumentFrom::StuckOn, _) => on.unwrap_or_else(|on| self.quote_how(q, on, unf)),
                (ArgumentFrom::After(j), Some((s, from)))
                    if let Some(&Frame::App(x)) = s.frames[from..from + takes].get(j as usize) =>
                {
                    self.quote_at_how(q, &s.at(from + j as usize), x, unf)
                }
                (ArgumentFrom::After(_), _) => return None,
                (ArgumentFrom::Con(c, fields), _) => {
                    let fields = args.split_off(args.len().checked_sub(fields as usize)?);
                    self.constructor_at(c, &fields)
                }
            };
            args.push(u);
        }
        let head = self.quote_function(&Clause { of, motive });
        Some((
            (args.into_iter()).fold(head, |f, u| self.ts.add(Tm::App(f, u))),
            takes,
        ))
    }
}
