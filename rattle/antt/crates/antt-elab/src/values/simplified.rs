// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The choice behind `Goal.computed` (s7 §7.2): of a call and its unfoldings, which one a reader is shown. The call as written is kept unless a match or
//! projection has gone through, a proof has to begin with what the name hides, or many words shrink to few.

use super::calls::{Asked, Head, Link, WrittenCalls, arguments};
use super::read::{At, Frame, How, Q, Reader, Spine, Unfolding, Whnf};
use crate::elab::derived::free_levels;
use crate::elab::termmap::size_at_most;
use antt_terms::syntax::{DefId, TmId};
use antt_text::names::Made;
use antt_text::readback::Stands;
use antt_values::{Machine, Tag, Val, View};

mod fires;
mod long;
mod texts;

use fires::{Fired, Sort, waiting};
pub(super) use long::words;
pub(super) use texts::{Heads, headed_by_an_elimination};

/// What may be spent on computing a statement under a λ, or the value of a `let`. A part that takes more is not shown computed.
pub(super) const STATEMENT_STEPS: u64 = 32_768;
/// What one look for a clause that fires under a type's name may spend. A look that runs out is made once more, since one long computation can use it up.
const LOOK_STEPS: u64 = 4_096;
/// How many levels below a definition's arguments that look still counts parts as given to it.
const OWN_PARTS_DEEP: u32 = 3;

impl Reader<'_, '_> {
    /// What `v` comes to once no definition that antt made and numbered (`f.@3`) heads it, since no text can name those. Nothing else is unfolded.
    pub(crate) fn through_the_numbered(&mut self, mut v: Val) -> Val {
        loop {
            let w = self.force(v);
            let Some(link) = self.link(w).filter(|it| self.is_numbered(it.def)) else {
                return v;
            };
            self.step();
            v = self.unfolding(w).v;
            if v == link.v {
                return v;
            }
        }
    }

    /// Chooses what is shown for `v`, which stands as `at` says: the value as it is, or a form on its way to the head form. The caller reads the parts of the choice.
    /// A reading with `asked` is made by this module, to measure a form or to look for a clause that fires. Any other sets `self.moved` if the choice is not `v`.
    pub(super) fn simplified(
        &mut self,
        q: Q,
        v: Val,
        at: Stands,
        asked: Option<&Asked<'_>>,
        calls: Option<&WrittenCalls<'_>>,
    ) -> Whnf {
        let first = self.through_solutions(v);
        let Some(calls) = calls
            .or(asked.and_then(|it| it.shapes))
            .filter(|_| first.glued)
        else {
            return first;
        };
        if let Some(look) = asked.filter(|it| it.counting.is_none()) {
            return self.looked_at(first, look, calls);
        }
        let key = (first.v, at, asked.is_some());
        let known = calls.weighed.borrow().get(&key).copied();
        let shown = known.unwrap_or_else(|| {
            let shown = self.shown(q, first, at, asked.is_some(), calls);
            // (a choice that the steps cut short is not kept)
            if self.steps() <= q.until {
                calls.weighed.borrow_mut().insert(key, shown);
            }
            shown
        });
        self.moved |= shown.v != first.v && asked.is_none();
        shown
    }

    /// Follows `w` while something fires; where a proof begins, also to a Π or record type, or to an argument that is handed on. Last come a later name and the rule
    /// for long calls. Those two take readings of their own, so they are left out if the form is read for its length alone (`measured`).
    fn shown(
        &mut self,
        q: Q,
        mut w: Whnf,
        at: Stands,
        measured: bool,
        calls: &WrittenCalls<'_>,
    ) -> Whnf {
        let (first, taken) = (w, self.link(w).map_or(0, |it| waiting(&it)));
        loop {
            let Some(link) = self.link(w) else {
                return match self.is_a_long_list(w.v) {
                    true => self.maker_of_a_list(q, first, measured, calls),
                    false => w,
                };
            };
            if at == Stands::Inside && w == first && self.keeps_its_bare_name(&link) {
                return w;
            }
            if let Some((next, _)) = self.gives_way((&link, taken), calls) {
                w = next;
                continue;
            }
            if at != Stands::Inside {
                let end = self.end_of(w.v);
                if matches!(
                    self.m.view(end.v),
                    View::Pi(..) | View::RecTy(..) | View::Record(..)
                ) {
                    return end;
                }
                if let Some(it) = self.argument_handed_on(&link, calls) {
                    w = it;
                    continue;
                }
            }
            if measured {
                return w;
            }
            let w = self.later_name(q, link, calls).unwrap_or(w);
            return self.shortened(q, w, false, calls);
        }
    }

    /// Whether `link` is a constant whose name antt did not make, with no argument and nothing taken of it.
    fn keeps_its_bare_name(&self, link: &Link) -> bool {
        link.frames().is_empty() && !self.is_numbered(link.def) && !self.is_generated(link.def)
    }

    /// Of a definition that only returns a parameter: the argument given for it, provided that its head can be typed here.
    fn argument_handed_on(&mut self, link: &Link, calls: &WrittenCalls<'_>) -> Option<Whnf> {
        (self.is_a_parameter(link.def, link.frames().len())?).then_some(())?;
        // (the side of a refusal may be a term)
        let sort = self.m.type_of(link.v);
        self.m.force(sort).as_universe()?;
        let next = self.unfolding(link.whnf());
        let unnamed =
            matches!(self.stuck(next), Some((Head::Var(x), _)) if calls.is_out_of_scope(x));
        (link.rest().is_empty() && next.v != link.v && !unnamed).then_some(next)
    }

    /// A type's definition that stands for a call of another gives way to that call if a clause fires among the call's arguments. One that fires in the definition's own
    /// arguments does not count, since it fires under the name too. Of a chain of such definitions the innermost decides.
    fn later_name(&mut self, q: Q, first: Link, calls: &WrittenCalls<'_>) -> Option<Whnf> {
        self.m.meter.probe();
        let mut chain = vec![first];
        while let Some(last) = chain.last().filter(|it| it.rest().is_empty())
            && self.states_a_type(last.def)
            && self.sort_of_call(last, calls) == Sort::StandsFor
            && let next = self.unfolding(last.whnf())
            && let Some(next) = self.link(next).filter(|it| it.rest().is_empty())
            && matches!(
                self.sort_of_call(&next, calls),
                Sort::StandsFor | Sort::Native
            )
        {
            self.step();
            chain.push(next);
        }
        let mut pairs = chain.windows(2).rev();
        pairs
            .find(|it| self.fires_among_the_arguments(q, (&it[0], &it[1]), calls))
            .map(|it| it[1].whnf())
    }

    /// Whether a clause fires, or a native operation computes, in the arguments of `next`, outside what `name` was given.
    fn fires_among_the_arguments(
        &mut self,
        q: Q,
        (name, next): (&Link, &Link),
        calls: &WrittenCalls<'_>,
    ) -> bool {
        self.m.meter.probe();
        let mut look = Asked {
            shapes: Some(calls),
            ..Asked::default()
        };
        let mut parts = Vec::from_iter(arguments(name.frames()).map(|it| (it, 0)));
        while let Some((part, deep)) = parts.pop() {
            self.step();
            let w = self.force(part);
            look.own.extend([part, w.v]);
            let its = match (self.link(w), self.m.view(w.v)) {
                _ if deep == OWN_PARTS_DEEP => continue,
                (Some(call), _) => arguments(call.frames()).collect(),
                (_, View::Rec(_, fields) | View::Con(_, fields)) => fields.to_vec(),
                _ => continue,
            };
            parts.extend(its.into_iter().map(|it| (it, deep + 1)));
        }
        let how = How {
            eliminators_as_written: true,
            calls: Some(Stands::Inside),
            asked: Some(&look),
            ..Unfolding::Everything.into()
        };
        (0..2).any(|_| {
            let q = q.within(self.steps() + LOOK_STEPS);
            self.quote_spine(q, &next.spine, usize::MAX, how);
            look.fired.get() || self.steps() <= q.until
        });
        look.fired.get()
    }

    /// [`Self::shown`] for that look: it notes a clause that fires, and stops at what the definition was given.
    fn looked_at(&mut self, mut w: Whnf, look: &Asked<'_>, calls: &WrittenCalls<'_>) -> Whnf {
        let (first, taken) = (w, self.link(w).map_or(0, |it| waiting(&it)));
        while let Some(link) =
            (self.link(w)).filter(|it| w != first || !self.keeps_its_bare_name(it))
        {
            let Some((next, fired)) = self.gives_way((&link, taken), calls) else {
                break;
            };
            let own = |it: &Whnf| look.own.contains(&it.v);
            if self.names_on_the_way(&link, calls).iter().any(own) {
                look.own_met.set(true);
                break;
            }
            look.fired.update(|had| had || fired == Fired::AClause);
            w = next;
        }
        w
    }

    /// Whether `v` is a native number, character or string.
    pub(super) fn is_a_literal(&self, v: Val) -> bool {
        Machine::is_literal(v)
    }

    /// The one thing that computes in code under a λ: `(f c).x` gives `c.a.b`, if `f` is written as a record, each definition on the way only calls and projects,
    /// and the place can write the variable and the labels.
    pub(super) fn path_that_it_comes_to(
        &mut self,
        u: Whnf,
        calls: &WrittenCalls<'_>,
    ) -> Option<Whnf> {
        let fields = |frames: &[Frame]| frames.iter().all(|it| matches!(it, Frame::Proj(_)));
        let (mut w, first) = (u, self.link(u)?);
        (!first.rest().is_empty()).then_some(())?;
        while let Some(link) = self.link(w) {
            self.step();
            let field = match link.rest().first() {
                Some(&Frame::Proj(label)) => Some(self.name(label)),
                _ => None,
            };
            let body = self.body_in_the_open(link.def)?;
            let plain = fields(link.rest())
                && texts::calls_and_projects(self.ts, body, field, w == u)
                && matches!(
                    self.sort_of_call(&link, calls),
                    Sort::StandsFor | Sort::Eliminates
                );
            plain.then_some(())?;
            w = self.unfolding(w);
        }
        let (_, path) = self.stuck(w)?;
        let View::Var(level) = self.m.view(path.head) else {
            return None;
        };
        (fields(&path.frames) && !calls.is_out_of_scope(level)).then_some(())?;
        (!self.takes_a_hidden_field(&path, calls)).then_some(w)
    }

    /// Whether the place cannot write one of the fields that the stuck value takes.
    fn takes_a_hidden_field(&mut self, stuck: &Spine, calls: &WrittenCalls<'_>) -> bool {
        (stuck.frames.iter().enumerate()).any(|(k, frame)| {
            let Frame::Proj(label) = *frame else {
                return false;
            };
            let (label, of) = (self.name(label), self.stuck_type_under(Val::NONE, stuck, k));
            of.is_some_and(|of| self.is_hidden((of, label), calls))
        })
    }

    /// A proposition under a λ (`v`; `q` lies before the binder) is read both ways. The computed reading wins on three terms: done in [`STATEMENT_STEPS`],
    /// no more than twice as many nodes, every variable in scope. The loser's entries leave `kept`, and `statements` records the try.
    pub(super) fn a_statement(
        &mut self,
        q: Q,
        at: &At<'_>,
        v: Val,
        (&as_written, &computing): (&How<'_>, &How<'_>),
    ) -> TmId {
        let (under, calls) = (q.bind(), computing.written_calls);
        let Some(calls) = calls else {
            return self.quote_at_how(under, at, v, as_written);
        };
        calls.statements.inspect(|tried| tried.set(true));
        let before = calls.kept.borrow().len();
        let written = self.quote_at_how(under, at, v, as_written);
        let for_the_written = calls.kept.borrow_mut().split_off(before);
        let (within, moved) = (under.within(self.steps() + STATEMENT_STEPS), self.moved);
        let computed = self.quote_at_how(within, at, v, computing);
        let mut in_scope = true;
        free_levels(self.ts, computed, under.lvl, &mut |it| {
            in_scope &= !calls.is_out_of_scope(it)
        });
        if in_scope
            && self.steps() <= within.until
            && size_at_most(self.ts, written, usize::MAX)
                .is_some_and(|n| size_at_most(self.ts, computed, 2 * n).is_some())
        {
            return computed;
        }
        self.moved = moved;
        let mut kept = calls.kept.borrow_mut();
        kept.truncate(before);
        kept.extend(for_the_written);
        written
    }

    fn is_numbered(&self, d: DefId) -> bool {
        self.is_named(d, antt_text::names::numbered_by_antt)
    }

    fn is_generated(&self, d: DefId) -> bool {
        self.is_named(d, |name| Made::Generated.above(name).is_some())
    }

    fn is_a_function(&self, v: Val) -> bool {
        v.tag() == Tag::Lam || matches!(self.m.view(v), View::ExtLam(_))
    }
}
