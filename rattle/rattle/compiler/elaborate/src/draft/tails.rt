// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each exit releases on its way, as lists that share their ends.
//!
//! So a draft doesn't grow with its exits times its variables.

ghost { from Rattle.elaborate.specs.Internal.Bound use bound };
ghost { from Rattle.elaborate.specs.Internal.Drafting use Has, Keeps };
ghost { from Rattle.elaborate.specs.Internal.Ends use cleanup_end, place_end, tails_end };
ghost { from RattleLemmas.Options use IfSome };

use crate::draft::{Cleanup, Depth, Draft, ScopeId};
use crate::op::{Name, Op};
use crate::place::Place;
use base::Span;

pub(crate) type TailId = usize;

/// A release, and those that follow it on the way to one target.
#[derive(Clone, Copy)]
pub(crate) struct Tail {
    pub(crate) place: Place,
    pub(crate) scope: ScopeId,
    pub(crate) is_waiting: bool,
    /// A return's is the outermost scope.
    pub(crate) target: Depth,
    pub(crate) rest: Option<TailId>,
    /// How many exits start with it.
    pub(crate) exits: u64,
    /// The latest tail to lead here. The next exit can have no other in common with an earlier one.
    latest: Option<TailId>,
}

#[derive(Drop)]
pub(crate) struct Tails {
    all: Vec<Tail>,
    /// The latest to lead straight to each target.
    latest: Vec<Option<TailId>>,
}

impl Tails {
    pub fn new() -> Self
        ensures { tails_end result ≤ 0 }
    {
        Tails {
            all: Vec::new(),
            latest: Vec::new(),
        }
    }

    pub fn clear(&mut self)
        ensures { tails_end self.new ≤ 0 }
    {
        self.all.clear();
        self.latest.clear();
    }

    /// Puts a scope's waiting operands, or else its other places, in front of `rest`.
    fn add_all(
        &mut self,
        cleanups: &[Cleanup],
        scope: ScopeId,
        is_waiting: bool,
        target: Depth,
        mut rest: Option<TailId>,
    ) -> Option<TailId>
        ensures { tails_end self.new ≤ max (tails_end self.old) (bound cleanups.now cleanup_end) }
    {
        for index in 0..cleanups.len() {
            if let Some(place) = released(cleanups[index], is_waiting) {
                rest = Some(self.add(Tail {
                    place,
                    scope,
                    is_waiting,
                    target,
                    rest,
                    exits: 0,
                    latest: None,
                }));
            }
        }
        rest
    }

    /// In `(a()?, b()?, c()?)`, each exit has a new temporary to release after the same operands.
    /// It is put into the earlier exits' lists too, where it is still empty.
    #[inline(always)]
    fn add(&mut self, it: Tail) -> TailId
        ensures { tails_end self.new ≤ max (tails_end self.old) (place_end it.place) }
    {
        let mut latest = None;
        if let Some(id) = self.latest_beside(it)
            && id < self.all.len()
        {
            let old = self.all[id];
            if old.place == it.place && old.scope == it.scope && old.is_waiting == it.is_waiting {
                self.replace(
                    id,
                    Tail {
                        rest: it.rest,
                        ..old
                    },
                );
                return id;
            }
            if old.is_waiting && !it.is_waiting {
                latest = Some(id);
            }
        }
        self.push(Tail { latest, ..it })
    }

    #[inline(always)]
    fn latest_beside(&self, it: Tail) -> Option<TailId> {
        match it.rest {
            Some(rest) => self.all.get(rest)?.latest,
            None => *self.latest.get(it.target)?,
        }
    }

    fn push(&mut self, it: Tail) -> TailId
        ensures { tails_end self.new ≤ max (tails_end self.old) (place_end it.place) }
    {
        let id = self.all.len();
        if let Some(rest) = it.rest
            && let Some(old) = self.get(rest)
        {
            self.replace(
                rest,
                Tail {
                    latest: Some(id),
                    ..old
                },
            );
        } else {
            set_growing(&mut self.latest, it.target, id);
        }
        self.all.push(it);
        id
    }

    fn count_exit(&mut self, id: TailId)
        ensures { tails_end self.new ≤ tails_end self.old }
    {
        if let Some(old) = self.get(id) {
            let exits = old.exits.saturating_add(1);
            self.replace(id, Tail { exits, ..old });
        }
    }

    #[inline(always)]
    fn get(&self, id: TailId) -> Option<Tail>
        ensures { IfSome result (λ it. place_end it.place ≤ tails_end self.now) }
    {
        if id < self.all.len() {
            Some(self.all[id])
        } else {
            None
        }
    }

    #[inline(always)]
    fn replace(&mut self, id: TailId, it: Tail)
        ensures { tails_end self.new ≤ max (tails_end self.old) (place_end it.place) }
    {
        if id < self.all.len() {
            self.all[id] = it;
        }
    }
}

impl Draft {
    #[inline(always)]
    pub fn tail(&self, id: TailId) -> Option<Tail>
        ensures { IfSome result (λ it. Has self.now it.place) }
    {
        self.tails.get(id)
    }

    /// The outermost open scope in this range that has a `finally` block, or else the range's end.
    pub fn first_finally(&self, start: Depth, end: Depth) -> Depth
        requires { end ≤ self.now.depth }
        ensures { result ≤ end }
    {
        for depth in start..end {
            if let Some(scope) = self.scope_at(depth)
                && has_finally(self.cleanups(scope))
            {
                return depth;
            }
        }
        end
    }

    /// Releases all that the open scopes from `target` up to `end` hold. The exit has to come next.
    pub fn release_before_exit(&mut self, span: Span, target: Depth, end: Depth)
        requires { end ≤ self.old.depth }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        if !self.is_reachable() {
            return;
        }
        let mut rest = None;
        for depth in target..end {
            if let Some(scope) = self.scope_at(depth) {
                rest = self.add_tails(scope, target, rest);
            }
        }
        if let Some(first) = rest {
            self.tails.count_exit(first);
            self.append(span, Name::None, Op::Leave(first));
        }
    }

    #[inline(always)]
    fn add_tails(&mut self, scope: ScopeId, target: Depth, rest: Option<TailId>) -> Option<TailId>
        requires { scope < self.old.scopes }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let cleanups = &self.scopes[scope as usize].cleanups;
        let others = self.tails.add_all(cleanups, scope, false, target, rest);
        self.tails.add_all(cleanups, scope, true, target, others)
    }
}

#[inline(always)]
fn released(cleanup: Cleanup, is_waiting: bool) -> Option<Place>
    ensures { IfSome result (λ it. place_end it ≤ cleanup_end cleanup) }
{
    match cleanup {
        Cleanup::Waiting(place) if is_waiting => Some(place),
        Cleanup::Release(place) if !is_waiting => Some(place),
        _ => None,
    }
}

fn has_finally(cleanups: &[Cleanup]) -> bool {
    cleanups.iter().any(|it| matches!(it, Cleanup::Finally(_)))
}

fn set_growing(latest: &mut Vec<Option<TailId>>, target: Depth, id: TailId) {
    while latest.len() <= target {
        latest.push(None);
    }
    latest[target] = Some(id);
}
