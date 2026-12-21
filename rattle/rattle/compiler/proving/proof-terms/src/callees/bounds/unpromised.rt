// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the goals that need a guarantee which some function doesn't give. It changes only their advice.

use crate::builder::Builder;
use crate::items::Callable;
use base::{ItemId, Name};

/// A goal that needs a function to end, or not to panic, whose contract promises that at no arguments.
#[derive(Clone, Drop)]
pub struct Unpromised {
    pub goal: String,
    pub function: ItemId,
    pub is_about_ending: bool,
    /// Otherwise it is a method of one of the callee's bounds.
    pub is_callee: bool,
    /// The macro that the call is in, unless the function is this crate's own.
    pub in_macro: Option<Name>,
    /// Whether the call has to end whatever its caller's marks say, since a lock is held.
    pub is_for_lock: bool,
}

/// Where a walk through a callee's bounds found no default guarantee.
#[derive(Clone, Copy)]
pub(crate) struct Stop<'a> {
    pub(super) function: Callable<'a>,
    pub(super) is_callee: bool,
}

impl<'a> Builder<'a> {
    /// These two go between a walk that has failed and the goal that takes its place.
    pub(crate) fn note_endless(&mut self, call: &str) {
        if let Some(stop) = self.calling.stop
            && !stop.function.summary().may_be_total
            && !self.keeps_marks_too()
            && (self.is_total_by_default(self.own) || self.own.summary().says_only_when_it_panics())
        {
            self.note_unpromised(&format!("{call}-ends"), stop, true);
        }
    }

    pub(crate) fn note_panicking(&mut self, call: &str) {
        if let Some(stop) = self.calling.stop
            && !stop.function.summary().never_panics
            && !stop.function.summary().has_guarantees
            && self.panics_only_by_bounds(self.own)
        {
            self.note_unpromised(&format!("{call}-allowed"), stop, false);
        }
    }

    fn note_unpromised(&mut self, goal: &str, stop: Stop<'a>, is_about_ending: bool) {
        if self.is_hidden_method(stop.function) {
            return;
        }
        let is_own = self.plan.is_own(stop.function.id());
        let unpromised = Unpromised {
            goal: self.unused_goal_name(goal),
            function: stop.function.id(),
            is_about_ending,
            is_callee: stop.is_callee,
            in_macro: if is_own { None } else { self.macro_here() },
            is_for_lock: is_about_ending && self.must_end(),
        };
        self.calling.unpromised.push(unpromised);
    }

    fn macro_here(&self) -> Option<Name> {
        let start = self.function.site(self.walk.point).span().start();
        for (name, wrote) in self.written?.macros {
            if wrote.start() <= start && start - wrote.start() < wrote.len() {
                return Some(name.clone());
            }
        }
        None
    }
}
