// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The boxes whose value has been borrowed mutably, so that another of its fields can be borrowed too.

ghost { from Rattle.elaborate.specs.Internal.Drafting use Has, HasAny, Keeps };

use crate::draft::scopes::has_another_way;
use crate::draft::{Depth, Draft, Ending, Frame, Kind, ScopeId};
use crate::op::{Op, Rvalue};
use crate::place::Place;

#[derive(Clone, Copy)]
pub(super) struct OpenedBox {
    boxed: Place,
    /// The variable that leads to the box.
    root: Place,
    content: Place,
    /// The borrow has surely been made until this statement, or its present arm, ends.
    within: Depth,
    /// How many loops were open.
    loops: usize,
    /// The innermost scope then.
    scope: ScopeId,
    /// How many ops there were.
    position: usize,
    /// No op before this position replaces the box through a raw pointer.
    checked: usize,
}

impl Draft {
    pub fn has_opened(&self) -> bool {
        !self.opened.is_empty()
    }

    /// `content` is behind a reference that lasts for `scope`.
    pub fn note_opened(&mut self, boxed: Place, content: Place, scope: ScopeId)
        requires { Has self.old boxed }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let it = OpenedBox {
            boxed,
            root: self.places.root(boxed),
            content,
            within: depth_of_certainty(&self.frames, scope),
            loops: self.open_loops(),
            scope: self.innermost_scope(),
            position: self.ops.len(),
            checked: self.ops.len(),
        };
        self.opened.push(it);
    }

    /// Where the statements start that are new since the box was opened, or since this was last asked.
    pub fn take_unchecked(&mut self, boxed: Place) -> Option<usize>
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let end = self.ops.len();
        check_until(&mut self.opened, boxed, end)
    }

    /// A later turn of a loop may have used the box.
    pub fn opened_content(&self, boxed: Place, is_written: bool) -> Option<Place>
        ensures { HasAny self.now result }
    {
        let it = *self.opened.iter().find(|it| it.boxed == boxed)?;
        let is_usable = it.loops == self.open_loops() && (is_written || self.is_still_lent(it));
        if is_usable && it.content.index() < self.places.len() as usize {
            Some(it.content)
        } else {
            None
        }
    }

    /// Whether nothing can have used up the first borrow yet. Only then does a read go through the
    /// reference, since a shared borrow of that keeps the whole box from being read.
    fn is_still_lent(&self, it: OpenedBox) -> bool {
        if it.scope != self.innermost_scope() {
            return false;
        }
        for index in it.position..self.ops.len() {
            if matches!(self.ops[index].0, Op::Call(..)) {
                return false;
            }
        }
        true
    }

    /// The box that this place is inside. Its borrow is the op just before the call that opened it.
    pub fn lender_of(&self, inside: Place) -> Option<Place>
        requires { Has self.now inside }
        ensures { HasAny self.now result }
    {
        let holder = self.places.root(inside);
        let mut position = self.ops.len();
        loop {
            position = position.checked_sub(1)?;
            if matches!(self.op(position)?.0, Op::Call(result, ..) if result == holder) {
                return match self.op(position.checked_sub(1)?)?.0 {
                    Op::Assign(_, Rvalue::Borrow(_, boxed)) => Some(boxed),
                    _ => None,
                };
            }
        }
    }

    pub fn close_boxes(&mut self, ending: Ending)
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        if self.has_opened() {
            self.opened.retain(|it| stays_open(*it, ending));
        }
    }
}

fn check_until(opened: &mut Vec<OpenedBox>, boxed: Place, end: usize) -> Option<usize> {
    for index in 0..opened.len() {
        if let Some(it) = opened.get_mut(index)
            && it.boxed == boxed
        {
            return Some(std::mem::replace(&mut it.checked, end));
        }
    }
    None
}

fn stays_open(it: OpenedBox, ending: Ending) -> bool {
    match ending {
        Ending::Statement(ended) => it.within < ended,
        Ending::Assigned(root) => it.root != root,
    }
}

/// Of the innermost statement that is this scope's, or that may end without reaching here.
fn depth_of_certainty(frames: &[Frame], scope: ScopeId) -> Depth {
    for depth in (0..frames.len()).rev() {
        let frame = frames[depth];
        if has_another_way(frame) || (frame.kind == Kind::Scope && frame.scope == scope) {
            return depth;
        }
    }
    0
}
