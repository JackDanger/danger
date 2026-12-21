// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a thread is among the instances that a function reaches, and how many may be left.

use super::queue::Trail;
use base::ItemId;

/// A thread shows at most one trail for this many instances.
const INSTANCES_PER_TRAIL: u32 = 32;

/// A thread that is new to a function looks at all its callees again. Looking at this many takes
/// about as long as making one instance.
const CALLEES_PER_INSTANCE: u32 = 24;

/// A function or an instance, whose callees may be waiting.
#[derive(Clone, Copy)]
struct Caller {
    id: ItemId,
    /// How many instances waited before its callees, and with them.
    earlier: u32,
    with_callees: u32,
    /// How many had been made by then.
    made: u32,
}

#[derive(Drop)]
pub(crate) struct Progress {
    /// The function, and the part of another thread's trail that has been followed.
    passed: Vec<ItemId>,
    /// How many callees the function had looked at.
    explored: u32,
    /// How many other threads have been let in.
    followers: u32,
    /// The first is the last that was passed. Each of the others is a callee of the one before.
    callers: Vec<Caller>,
    made: u32,
    /// How many had been made when the latest trail was shown.
    shown_at: u32,
}

impl Progress {
    #[never_panics]
    pub(crate) fn new() -> Self {
        Progress {
            passed: Vec::new(),
            explored: 0,
            followers: 0,
            callers: Vec::new(),
            made: 0,
            shown_at: 0,
        }
    }

    #[total]
    pub(crate) fn function(&self) -> Option<ItemId> {
        self.passed.first().copied()
    }

    #[never_panics]
    pub(crate) fn start(&mut self, function: ItemId, explored: u32, followers: u32, waiting: u32) {
        self.passed.clear();
        self.explored = explored;
        self.followers = followers;
        self.made = 0;
        self.shown_at = 0;
        self.pass(function, waiting);
    }

    #[never_panics]
    pub(crate) fn forget(&mut self) {
        self.passed.clear();
        self.callers.clear();
    }

    /// Only its callees wait.
    #[never_panics]
    pub(crate) fn pass(&mut self, id: ItemId, waiting: u32) {
        self.passed.push(id);
        self.callers.clear();
        self.callers.push(Caller {
            id,
            earlier: 0,
            with_callees: waiting,
            made: self.made,
        });
    }

    /// The latest to wait is handed out first, so fewer wait once an instance's callees are done.
    #[never_panics]
    pub(crate) fn enter(&mut self, id: ItemId, earlier: u32, with_callees: u32) {
        while self.callers.last().is_some_and(|it| it.earlier > earlier) {
            self.callers.pop();
        }
        self.made = self.made.saturating_add(1);
        self.callers.push(Caller {
            id,
            earlier,
            with_callees,
            made: self.made,
        });
    }

    /// `None` if it isn't worth following.
    #[never_panics]
    pub(crate) fn trail(&mut self, waiting: u32, idle: u32) -> Option<Trail> {
        if self.made.saturating_sub(self.shown_at) < INSTANCES_PER_TRAIL {
            return None;
        }
        let left = self.estimate_left(waiting);
        let room = self.room_for(left).min(idle);
        if left == 0 || (room == 0 && self.followers == 0) {
            return None;
        }

        self.shown_at = self.made;
        self.followers = self.followers.saturating_add(room);
        let (function, passed) = self.passed.split_first()?;
        let mut instances = passed.to_vec();
        for caller in self.callers.iter().skip(1) {
            if caller.earlier < waiting {
                instances.push(caller.id);
            }
        }
        Some(Trail {
            function: *function,
            explored: self.explored,
            followers: self.followers,
            room,
            instances,
        })
    }

    /// Each thread should get at least as much work as it repeats.
    #[never_panics]
    fn room_for(&self, left: u32) -> u32 {
        let repeated = self.explored / CALLEES_PER_INSTANCE + 1;
        (left / repeated)
            .saturating_sub(1)
            .saturating_sub(self.followers)
    }

    /// Each callee that waits may lead to as many instances as its caller's others did on average.
    #[never_panics]
    fn estimate_left(&self, mut waiting: u32) -> u32 {
        let mut left = 0u32;
        for caller in self.callers.iter().rev() {
            let remaining = waiting.saturating_sub(caller.earlier);
            let taken = caller.with_callees.saturating_sub(waiting).max(1);
            let each = (self.made.saturating_sub(caller.made) / taken).max(1);
            left = left.saturating_add(remaining.saturating_mul(each));
            waiting = waiting.min(caller.earlier);
        }
        left
    }
}
