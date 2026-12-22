// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is left of a walk. It is on the heap, so deep nesting can't overflow the stack.
//!
//! A function that would call itself, even through others, leaves a task for that call and for each
//! step after it. A task hands an operand or a place to a later one on a stack.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, Settles };
ghost { from Rattle.elaborate.specs.Internal.Waiting use Agenda, AllWait, wanted };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasAll, HasNothingOpen, HasValue, HasValues, IsReady
};
ghost { from native.List use length as vec_len };
ghost { from std.List use reverse };

use crate::op::Value;
use crate::place::Place;
use crate::walk::functions::InClosure;
use crate::walk::task::Task;
use crate::walk::{Open, Walk};
use base::{SmallVec, Snapshot};
use std::marker::Model;

/// Leaves tasks that run in the order written, before those that were left earlier. A call
/// following `after` is made at once, and the tasks that it leaves run first. The tasks' fields
/// are evaluated before that call, from the last task back.
macro_rules! then {
    ($walk:expr, $todo:expr, after $call:expr, [$($tasks:tt)*]) => {{
        then!($walk, $todo, [$($tasks)*]);
        $call
    }};
    ($walk:expr, $todo:expr, [$last:expr $(,)?]) => {
        $todo.push($walk, $last)
    };
    ($walk:expr, $todo:expr, [$first:expr, $($later:tt)+]) => {{
        then!($walk, $todo, [$($later)+]);
        $todo.push($walk, $first)
    }};
}

pub(crate) use then;

/// The function around a closure, while the closure is drafted.
#[derive(Drop)]
struct Outer<'a> {
    closure: InClosure,
    open: Open,
    values: Vec<Value>,
    places: Vec<Place>,
    seen: Snapshot<Walk<'a>>,
}

#[derive(Drop)]
enum Entry<'a> {
    /// With the walk's `is_outermost` when it was pushed, which it runs under.
    Task(Task<'a>, bool),
    /// The entries before it are for the function, and those after it for the closure.
    Closure(Box<Outer<'a>>),
}

#[derive(Drop)]
pub(crate) struct Tasks<'a> {
    /// The next is last.
    entries: Vec<Entry<'a>>,
    values: Vec<Value>,
    places: Vec<Place>,
    /// The walk as it was when something was last added here. Every id here was valid in it.
    seen: Snapshot<Walk<'a>>,
    ghost invariant: {
        AllWait seen.value (reverse entries)
          × HasValues seen.value values
          × HasAll seen.value places
    },
}

impl<'a> Model for Tasks<'a> {
    ghost Value = { Agenda };

    ghost Tasks = {
        λ entries values places seen. record {
          draft = seen.value.open.draft;
          types = seen.value.cx.types;
          tree = seen.value.tree.now;
          values = vec_len values;
          places = vec_len places;
          next = wanted (reverse entries);
        }
    };
}

impl<'a> Tasks<'a> {
    ghost {
      from Rattle.elaborate.specs.Internal.Scheduling use
        CanPush, Follows, Gains, IsSettled, Pushes, Settles
    };
    ghost {
      from Rattle.elaborate.specs.Internal.Walking use
        CanLeave, Has, HasNothingOpen, HasValue, HasValues, IsReady, reopened
    };

    pub fn new(walk: &Walk<'a>) -> Self
        requires { IsReady walk.now × HasNothingOpen walk.now }
        ensures { IsSettled walk.now result }
    {
        Tasks {
            entries: Vec::with_capacity(limits::USUAL_TASKS),
            values: Vec::new(),
            places: Vec::new(),
            seen: Snapshot::of(walk),
        }
    }

    /// It runs before those that are here already.
    #[inline(always)]
    pub fn push(&mut self, walk: &Walk<'a>, task: Task<'a>)
        requires { CanPush walk.now self.old task }
        ensures { Follows walk.now self.new × Pushes self.old self.new task }
    {
        self.entries.push(Entry::Task(task, walk.is_outermost));
        self.seen = Snapshot::of(walk);
    }

    /// The walk has just set `outer` aside, and started the closure's draft.
    pub fn enter_closure(&mut self, walk: &Walk<'a>, closure: InClosure, outer: Open)
        requires closure {
            IsReady walk.now × HasNothingOpen walk.now × CanLeave walk.now closure outer
        }
        requires outer { IsSettled (reopened walk.now outer) self.old }
        ensures { IsSettled walk.now self.new }
    {
        let it = Outer {
            closure,
            open: outer,
            values: std::mem::replace(&mut self.values, Vec::new()),
            places: std::mem::replace(&mut self.places, Vec::new()),
            seen: std::mem::replace(&mut self.seen, Snapshot::of(walk)),
        };
        self.entries.push(Entry::Closure(Box::new(it)));
    }

    /// Says whether there was anything left to do.
    #[inline(always)]
    pub fn run_next(&mut self, walk: &mut Walk<'a>) -> bool
        requires { IsSettled walk.old self.old }
        ensures settles { Settles walk.old walk.new self.new }
        ensures done { result ≡ false → HasNothingOpen walk.new }
    {
        match self.entries.pop() {
            Some(Entry::Task(task, is_outermost)) => {
                walk.is_outermost = is_outermost;
                walk.perform(self, task);
            }
            Some(Entry::Closure(it)) => {
                let Outer {
                    closure,
                    open,
                    values,
                    places,
                    seen,
                } = Box::into_inner(it);
                (self.values, self.places, self.seen) = (values, places, seen);
                walk.leave_closure(closure, open);
            }
            None => return false,
        }
        true
    }

    #[inline(always)]
    pub fn give_value(&mut self, walk: &Walk<'a>, value: Value)
        requires { Follows walk.now self.old × HasValue walk.now value }
        ensures { Follows walk.now self.new × Gains self.old self.new 1 0 }
    {
        self.values.push(value);
        self.seen = Snapshot::of(walk);
    }

    #[inline(always)]
    pub fn give_place(&mut self, walk: &Walk<'a>, place: Place)
        requires { Follows walk.now self.old × Has walk.now place }
        ensures { Follows walk.now self.new × Gains self.old self.new 0 1 }
    {
        self.places.push(place);
        self.seen = Snapshot::of(walk);
    }

    /// The one that was given last.
    #[inline(always)]
    pub fn take_value(&mut self, walk: &Walk<'a>) -> Value
        requires { Follows walk.now self.old × (0 < self.old.values) }
        ensures takes { Follows walk.now self.new × Gains self.new self.old 1 0 }
        ensures has { HasValue walk.now result }
    {
        self.values.pop().unwrap()
    }

    #[inline(always)]
    pub fn take_place(&mut self, walk: &Walk<'a>) -> Place
        requires { Follows walk.now self.old × (0 < self.old.places) }
        ensures takes { Follows walk.now self.new × Gains self.new self.old 0 1 }
        ensures has { Has walk.now result }
    {
        self.places.pop().unwrap()
    }

    /// The last ones, in the order in which they were given.
    pub fn take_values(&mut self, walk: &Walk<'a>, count: usize) -> SmallVec<Value>
        requires { Follows walk.now self.old × (count ≤ self.old.values) }
        ensures takes { Follows walk.now self.new × Gains self.new self.old count 0 }
        ensures values { HasValues walk.now result × (length result ≡ count) }
    {
        let start = self.values.len() - count;
        let taken = SmallVec::from_slice(&self.values[start..]);
        self.values.truncate(start);
        taken
    }
}
