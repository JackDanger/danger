// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals that are sure to have values at one point of a walk, and where several ways meet.

ghost {
  from Rattle.specializer.specs.Internal.Nested.Sure use
    AreWanted, Fits, IsInside, Lands, Meets, Notes, Sets, Starts, Undoes, is_flagged
};
ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreBelow };

use crate::table::Table;
use mir::Local;

#[derive(Clone, Copy)]
struct Mark {
    is_sure: bool,
    /// How many late statements there are up to the last one that reads it, as far as is known.
    last_read: u32,
}

/// A local with no mark isn't watched.
const UNWATCHED: Mark = Mark {
    is_sure: true,
    last_read: 0,
};

#[derive(Drop)]
pub(super) struct Sure {
    marks: Table<Mark>,
    /// The watched locals that have been assigned on every way here, so that a way can be undone.
    trail: Table<Local>,
    /// How many late statements the walk has come to.
    late_count: u32,
    /// No way leads here, so everything is sure.
    pub(super) is_dead: bool,
}

/// A point where ways meet.
#[derive(Drop)]
pub(super) struct Join {
    /// The trail's length where the ways parted.
    start: u32,
    is_reached: bool,
    /// What each way so far has assigned since then.
    common: Vec<Local>,
}

impl Sure {
    #[never_panics]
    pub(super) fn new() -> Self {
        Sure {
            marks: Table::new(),
            trail: Table::new(),
            late_count: 0,
            is_dead: false,
        }
    }

    /// Gives whether any local has to be watched. A parameter always has a value.
    #[never_panics]
    pub(super) fn watch(&mut self, is_watched: &Table<bool>, parameter_count: u32) -> bool
        ensures { Starts is_watched.now parameter_count self.new result }
    {
        self.marks.clear();
        self.trail.clear();
        let mut watches = false;
        for local in 0..is_watched.len() {
            let is_sure = local < parameter_count || !is_watched.item(local);
            watches |= !is_sure;
            self.marks.push(Mark {
                is_sure,
                last_read: 0,
            });
        }
        watches
    }

    /// Goes back to the function's start. The last reads are kept.
    #[never_panics]
    pub(super) fn restart(&mut self)
        requires { IsInside self.old }
        ensures { Undoes self.old self.new 0 }
    {
        self.late_count = 0;
        self.undo(0);
    }

    #[inline]
    #[never_panics]
    pub(super) fn assign(&mut self, local: Local)
        requires { IsInside self.old }
        ensures { Sets self.old self.new [ local ] }
    {
        let mark = self.marks.item_if_any(local, UNWATCHED);
        if !mark.is_sure {
            self.marks.put(
                local,
                Mark {
                    is_sure: true,
                    ..mark
                },
            );
            self.trail.push(local);
        }
    }

    #[never_panics]
    pub(super) fn count_late(&mut self)
        ensures { Notes self.old self.new }
    {
        self.late_count = self.late_count.wrapping_add(1);
    }

    /// Notes that the statement which was counted last reads it, and gives whether it has a value.
    #[never_panics]
    pub(super) fn read(&mut self, local: Local) -> bool
        ensures same { Notes self.old self.new }
        ensures sure { result ≡ is_flagged self.old.marks local }
    {
        let Some(mark) = self.marks.find(local) else {
            return true;
        };
        let last_read = mark.last_read.max(self.late_count);
        self.marks.put(local, Mark { last_read, ..mark });
        mark.is_sure
    }

    /// A join of ways that part here, which none has reached yet.
    #[never_panics]
    pub(super) fn parting(&self) -> Join
        ensures {
            (result.start ≡ length self.now.trail)
            × (result.is_reached ≡ false)
            × (result.common ≡ [])
        }
    {
        Join {
            start: self.trail.len(),
            is_reached: false,
            common: Vec::new(),
        }
    }

    /// A loop's head, which the way into the loop has reached.
    #[never_panics]
    pub(super) fn head(&self) -> Join
        ensures {
            (result.start ≡ length self.now.trail)
            × (result.is_reached ≡ true)
            × (result.common ≡ [])
        }
    {
        Join {
            start: self.trail.len(),
            is_reached: true,
            common: Vec::new(),
        }
    }

    /// Lets this way reach the join.
    #[never_panics]
    pub(super) fn meet(&self, join: &mut Join)
        requires { IsInside self.now × Fits self.now join.old }
        ensures { Meets self.now join.old join.new }
    {
        if self.is_dead {
            return;
        }
        let so_far = if join.is_reached {
            join.common.as_slice()
        } else {
            self.trail.from(join.start)
        };
        join.common = self.wanted(so_far);
        join.is_reached = true;
    }

    /// Those that have values and are still to be read. Dropping the others keeps joins small.
    #[never_panics]
    fn wanted(&self, locals: &[Local]) -> Vec<Local>
        requires { AreBelow locals.now (length self.now.marks) }
        ensures wanted { AreWanted self.now locals.now result }
        ensures inside { AreBelow result (length self.now.marks) }
    {
        let mut kept = Vec::new();
        for local in locals {
            let mark = self.marks.item(*local);
            if mark.is_sure && mark.last_read > self.late_count {
                kept.push(*local);
            }
        }
        kept
    }

    /// Goes back to where the join's ways parted, to take the next one.
    #[never_panics]
    pub(super) fn leave(&mut self, join: &Join)
        requires { IsInside self.old }
        ensures { Undoes self.old self.new join.now.start }
    {
        self.undo(join.start);
    }

    #[never_panics]
    fn undo(&mut self, start: u32)
        requires { IsInside self.old }
        ensures { Undoes self.old self.new start }
    {
        for index in start..self.trail.len() {
            let local = self.trail.item(index);
            let mark = self.marks.item(local);
            self.marks.put(
                local,
                Mark {
                    is_sure: false,
                    ..mark
                },
            );
        }
        self.trail.truncate(start);
        self.is_dead = false;
    }

    /// Goes past the join by its last way.
    #[never_panics]
    pub(super) fn land(&mut self, mut join: Join)
        requires { IsInside self.old × Fits self.old join }
        ensures { Lands self.old join self.new }
    {
        if !join.is_reached {
            return;
        }
        self.meet(&mut join);
        self.undo(join.start);
        for local in &join.common {
            self.assign(*local);
        }
    }
}
