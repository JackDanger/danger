// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each open scope declares and cleans up.

ghost { from Rattle.elaborate.specs.Internal.Bound use bound };
ghost {
  from Rattle.elaborate.specs.Internal.Drafting use
    Has, HasAll, HasAny, HasCleanups, HasOperands, HasValues, IsAsDeep, Keeps
};
ghost {
  from Rattle.elaborate.specs.Internal.Ends use
    cleanup_end, cleanup_exprs, past, place_end, ty_end, value_terms
};
ghost { from RattleLemmas.Options use IfSome };

use crate::draft::{Cleanup, Declared, Depth, Draft, EmptiedBox, Ending, Frame, Kind, ScopeId};
use crate::op::{List, Value};
use crate::place::{Local, Origin, Place, Use};
use crate::walk::unnamed;
use base::checked::to_u32;
use base::{SmallVec, Span};
use std::collections::HashSet;
use typeck::Expr;
use types::Ty;

impl Draft {
    pub fn innermost_scope(&self) -> ScopeId
        ensures { result < self.now.scopes }
    {
        self.frame(self.depth() - 1).scope
    }

    /// The scope that keeps a temporary which is used as a place.
    pub fn keeper(&self) -> ScopeId
        ensures { result < self.now.scopes }
    {
        self.frame(self.depth() - 1).keeper
    }

    /// Until the innermost statement ends. The scope has to be open.
    pub fn set_keeper(&mut self, scope: ScopeId)
        requires { scope < self.old.scopes }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let depth = self.depth() - 1;
        self.frames[depth].keeper = scope;
    }

    pub fn scope_at(&self, depth: Depth) -> Option<ScopeId>
        requires { depth < self.now.depth }
        ensures { past result ≤ self.now.scopes }
    {
        let frame = self.frame(depth);
        if frame.kind == Kind::Scope {
            Some(frame.scope)
        } else {
            None
        }
    }

    #[inline(always)]
    pub(super) fn frame(&self, depth: Depth) -> Frame
        requires { depth < self.now.depth }
        ensures {
            (result.scope < self.now.scopes)
            × (result.keeper < self.now.scopes)
            × HasAny self.now result.destination
        }
    {
        self.frames[depth]
    }

    #[inline(always)]
    pub fn declare(&mut self, scope: ScopeId, local: Local, ty: Ty) -> Place
        requires { scope < self.old.scopes }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
        ensures typed { self.new.terms ≤ max self.old.terms (ty_end ty) }
    {
        let place = self.places.add_variable(local, ty);
        let it = &mut self.scopes[scope as usize];
        it.variables.push(Declared { place, local });
        place
    }

    /// It lasts as long as the parameters.
    pub fn add_temporary(&mut self, span: Span, ty: Ty) -> Place
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
        ensures typed { self.new.terms ≤ max self.old.terms (ty_end ty) }
    {
        self.declare(self.outermost_scope(), unnamed(span), ty)
    }

    pub fn schedule(&mut self, scope: ScopeId, cleanup: Cleanup)
        requires scope { scope < self.old.scopes }
        requires cleanup { cleanup_end cleanup ≤ self.old.places }
        ensures keeps { IsAsDeep self.old self.new }
        ensures names { self.new.exprs ≤ max self.old.exprs (cleanup_exprs cleanup) }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let it = &mut self.scopes[scope as usize];
        it.cleanups.push(cleanup);
    }

    /// For a temporary that has just been moved, so that later exits don't release it.
    pub fn unschedule(&mut self, place: Place)
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let scope = self.innermost_scope();
        let it = &mut self.scopes[scope as usize];
        if let Some(index) = last_release(&it.cleanups, place) {
            it.cleanups.remove(index);
        }
    }

    /// The same for many, by their indices, in one pass.
    pub fn unschedule_all(&mut self, places: HashSet<usize>)
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let scope = self.innermost_scope();
        let it = &mut self.scopes[scope as usize];
        remove_last_releases(&mut it.cleanups, places);
    }

    /// What has to outlast an `await` here, which is whatever is waiting to be released.
    pub fn suspend(&mut self) -> List
        ensures keeps { Keeps self.old self.new }
        ensures has { HasOperands self.new result }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let mut live = Vec::new();
        for depth in 0..self.depth() {
            if self.is_reachable()
                && let Some(scope) = self.scope_at(depth)
            {
                self.suspend_scope(scope, &mut live);
            }
        }

        let (start, len) = (to_u32(self.values.len()), to_u32(live.len()));
        self.values.extend_from_slice(&live);
        List { start, len }
    }

    fn suspend_scope(&mut self, scope: ScopeId, live: &mut Vec<Value>)
        requires scope { scope < self.old.scopes }
        requires live { HasValues self.old live.old }
        ensures keeps { Keeps self.old self.new }
        ensures live { HasValues self.new live.new }
        ensures typed {
            (self.new.terms ≤ self.old.terms)
            × (bound live.new value_terms ≤ bound live.old value_terms)
        }
    {
        let it = &mut self.scopes[scope as usize];
        it.has_await = true;
        for &cleanup in self.cleanups_since(scope, None).as_slice() {
            if let Cleanup::Release(place) | Cleanup::Waiting(place) = cleanup {
                let variable = self.places().root(place);
                self.mark(variable, Use::Suspended);
                live.push(Value::Copy(variable));
            }
        }
    }

    /// From the latest back to `end`.
    pub fn cleanups_since(&self, scope: ScopeId, end: Option<Cleanup>) -> SmallVec<Cleanup>
        requires { scope < self.now.scopes }
        ensures { HasCleanups self.now result }
    {
        let (all, mut later) = (self.cleanups(scope), SmallVec::new());
        for index in (0..all.len()).rev() {
            if Some(all[index]) == end {
                return later;
            }
            later.push(all[index]);
        }
        later
    }

    pub fn take_cleanups(&mut self, scope: ScopeId) -> SmallVec<Cleanup>
        requires { scope < self.old.scopes }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasCleanups self.old result }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let it = &mut self.scopes[scope as usize];
        let cleanups = SmallVec::from_slice(&it.cleanups);
        it.cleanups.clear();
        cleanups
    }

    /// The latest is last.
    pub fn cleanups(&self, scope: ScopeId) -> &[Cleanup]
        requires { scope < self.now.scopes }
        ensures { HasCleanups self.now result.now }
    {
        &self.scope(scope).cleanups
    }

    // Temporaries that a `let` keeps

    pub fn extend(&mut self, scope: ScopeId, expr: Expr)
        requires { scope < self.old.scopes }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        self.extended.push((expr, scope));
    }

    pub fn extended_count(&self) -> usize {
        self.extended.len()
    }

    pub fn truncate_extended(&mut self, count: usize)
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        self.extended.truncate(count);
    }

    pub fn scope_of_temporary(&self, expr: Expr) -> ScopeId
        ensures { result < self.now.scopes }
    {
        for index in 0..self.extended.len() {
            let (extended, scope) = self.extended[index];
            if extended == expr {
                return scope;
            }
        }
        self.keeper()
    }

    // Emptied boxes

    #[inline(always)]
    pub fn has_emptied(&self) -> bool {
        !self.emptied.is_empty()
    }

    /// The variable that stands for `*pointer`. Only an emptied box has one.
    pub fn content_behind(&mut self, pointer: Place) -> Option<Place>
        ensures keeps { Keeps self.old self.new }
        ensures has { HasAny self.new result }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        if !self.current_entry(pointer)?.is_box {
            return None;
        }
        self.content_of(pointer)
    }

    /// The variable to release when `boxed` is assigned. It needn't stand for `*boxed`.
    pub fn content_of(&mut self, boxed: Place) -> Option<Place>
        ensures keeps { Keeps self.old self.new }
        ensures has { HasAny self.new result }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let it = self.current_entry(boxed)?;
        if it.loops < self.open_loops() {
            self.mark(it.content, Use::UsedInLoop);
        }
        Some(it.content)
    }

    fn current_entry(&self, boxed: Place) -> Option<EmptiedBox>
        ensures { IfSome result (λ it. Has self.now it.content) }
    {
        for &it in &self.emptied {
            if it.is_current && it.boxed == boxed {
                return Some(it);
            }
        }
        None
    }

    /// Each variable that a box's value is ever moved to.
    pub fn contents_of(&self, boxed: Place) -> Vec<Place>
        ensures { HasAll self.now result }
    {
        all_contents(&self.emptied, boxed)
    }

    /// Whether it is such a variable, for any box.
    pub fn is_content(&self, variable: Place) -> bool {
        self.emptied.iter().any(|it| it.content == variable)
    }

    /// Whether an open loop may go on using what a box in this variable held before that loop.
    pub fn loops_over_content(&self, root: Place) -> bool {
        for &it in &self.emptied {
            let is_older = it.is_current && it.root == root && it.loops < self.open_loops();
            if is_older && self.places().is(it.content, Use::UsedInLoop) {
                return true;
            }
        }
        false
    }

    pub(super) fn open_loops(&self) -> usize {
        self.frames
            .iter()
            .filter(|it| it.kind == Kind::Loop)
            .count()
    }

    /// The open scope that releases a variable. A captured one goes with the parameters.
    pub fn releaser_of(&self, variable: Place) -> ScopeId
        ensures { result < self.now.scopes }
    {
        for depth in 0..self.depth() {
            if let Some(scope) = self.scope_at(depth)
                && self.cleanups(scope).contains(&Cleanup::Release(variable))
            {
                return scope;
            }
        }
        self.outermost_scope()
    }

    /// The last statement moved a box's value to `content`, which is now released wherever the box is.
    /// Unless `is_box`, `content` holds what a pattern took from an array or a struct.
    pub fn note_emptied(&mut self, boxed: Place, content: Place, scope: ScopeId, is_box: bool)
        requires boxed { Has self.old boxed }
        requires content { Has self.old content }
        requires scope { scope < self.old.scopes }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        // The content itself ends just after the box's variable.
        let root = self.mark_holders(boxed);
        let cleanups = self.take_cleanups(scope);
        if !cleanups.as_slice().contains(&Cleanup::Release(root)) {
            self.schedule(scope, Cleanup::Release(content));
        }
        for &cleanup in cleanups.as_slice() {
            if cleanup == Cleanup::Release(root) {
                self.schedule(scope, Cleanup::Release(content));
            }
            self.schedule(scope, cleanup);
        }

        let mut within = 0;
        for (depth, &frame) in self.frames.iter().enumerate() {
            if has_another_way(frame) || (frame.kind == Kind::Scope && frame.scope == scope) {
                within = depth;
            }
        }
        if self.has_loop_inside(scope) {
            self.mark(content, Use::OutlastsTurn);
        }
        if self.can_be_bypassed(scope) {
            self.mark(content, Use::MayBeUnfilled);
        }
        let loops = self.open_loops();
        self.emptied.push(EmptiedBox {
            boxed,
            is_box,
            root,
            content,
            within,
            loops,
            is_current: true,
        });
    }

    /// Whether a loop is open that began in this scope.
    fn has_loop_inside(&self, scope: ScopeId) -> bool {
        let mut found = false;
        for &frame in &self.frames {
            if frame.kind == Kind::Loop {
                found = true;
            } else if frame.kind == Kind::Scope && frame.scope == scope {
                found = false;
            }
        }
        found
    }

    /// Whether the rest of this scope might be reached without passing the present point.
    fn can_be_bypassed(&self, scope: ScopeId) -> bool {
        let mut found = false;
        for &frame in &self.frames {
            if frame.kind == Kind::Scope && frame.scope == scope {
                found = false;
            } else if has_another_way(frame) {
                found = true;
            }
        }
        found
    }

    /// Gives the variable that the box is in.
    fn mark_holders(&mut self, boxed: Place) -> Place
        requires { Has self.old boxed }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let mut holder = boxed;
        self.mark(holder, Use::HoldsEmptied);
        while let Origin::Inside(parent, _) = self.places().origin(holder) {
            self.mark(parent, Use::HoldsEmptied);
            holder = parent;
        }
        holder
    }

    #[inline(always)]
    pub fn forget_emptied(&mut self, ending: Ending)
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        self.close_boxes(ending);
        if !self.emptied.is_empty() {
            self.emptied = still_emptied(&self.emptied, ending);
        }
    }
}

fn still_emptied(all: &[EmptiedBox], ending: Ending) -> Vec<EmptiedBox>
    ensures {
        bound result (λ it. place_end it.content) ≤ bound all.now (λ it. place_end it.content)
    }
{
    let mut kept = Vec::new();
    for &it in all {
        let is_current = it.is_current && outlasts(it, ending);
        kept.push(EmptiedBox { is_current, ..it });
    }
    kept
}

fn outlasts(it: EmptiedBox, ending: Ending) -> bool {
    match ending {
        Ending::Statement(ended) => it.within < ended,
        Ending::Assigned(root) => it.root != root,
    }
}

fn all_contents(all: &[EmptiedBox], boxed: Place) -> Vec<Place>
    ensures { bound result place_end ≤ bound all.now (λ it. place_end it.content) }
{
    let mut contents = Vec::new();
    for &it in all {
        if it.boxed == boxed {
            contents.push(it.content);
        }
    }
    contents
}

fn last_release(cleanups: &[Cleanup], place: Place) -> Option<usize>
    ensures { IfSome result (λ it. it < length cleanups.now) }
{
    for index in (0..cleanups.len()).rev() {
        if matches!(cleanups[index], Cleanup::Release(it) | Cleanup::Waiting(it) if it == place) {
            return Some(index);
        }
    }
    None
}

fn remove_last_releases(cleanups: &mut Vec<Cleanup>, mut places: HashSet<usize>)
    ensures places { bound cleanups.new cleanup_end ≤ bound cleanups.old cleanup_end }
    ensures exprs { bound cleanups.new cleanup_exprs ≤ bound cleanups.old cleanup_exprs }
{
    let mut kept = Vec::new();
    while !places.is_empty()
        && let Some(last) = cleanups.pop()
    {
        let is_wanted = match last {
            Cleanup::Release(it) | Cleanup::Waiting(it) => places.remove(&it.index()),
            Cleanup::Finally(_) => false,
        };
        if !is_wanted {
            kept.push(last);
        }
    }
    while let Some(first) = kept.pop() {
        cleanups.push(first);
    }
}

/// Whether a statement's end might be reached without passing the present point.
pub(super) fn has_another_way(frame: Frame) -> bool {
    frame.is_left || !matches!(frame.kind, Kind::Scope | Kind::Block)
}
