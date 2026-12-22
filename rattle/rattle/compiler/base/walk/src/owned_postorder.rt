// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost {
  from Rattle.walk.specs.Postorder use
    Enters, EntersAlike, Finishes, IsPrefix, IsPrefixAnd, IsStart, IsStep, Matches, Opens, Replaces,
    Waits
};
ghost { from Rattle.walk.types use schedule-Stage as Stage };
ghost { from RattleLemmas.Lists use zip };
ghost { from RattleLemmas.Options use IsSome, option_to_list };
ghost { from std.List use map };

use crate::Step;
use crate::schedule::Schedule;

/// A [`crate::Postorder`] whose results can't be copied.
#[derive(Drop)]
pub struct OwnedPostorder<T: Copy, R> {
    schedule: Schedule<T>,
    values: Vec<R>,
    ghost matches: { Matches schedule (length values) },
}

impl<T: Copy, R> OwnedPostorder<T, R> {
    #[inline]
    pub fn new(root: T) -> Self
        ensures schedule { IsStart root result.schedule }
        ensures values { result.values ≡ [] }
    {
        OwnedPostorder {
            schedule: Schedule::new(root),
            values: Vec::new(),
        }
    }

    #[inline]
    pub fn step(&self) -> Step<T>
        ensures { IsStep self.now.schedule result }
    {
        self.schedule.step()
    }

    /// Visits the children, and then leaves `node`, which may differ from the node that was entered.
    #[inline]
    pub fn open(&mut self, node: T, children: &[T])
    where
        R: Drop,
        ensures schedule {
            Opens self.old.schedule
              (children.now ++ node ∷ self.old.schedule.waiting)
              (length children.now)
              self.new.schedule
        }
        ensures values {
            self.new.values ≡ take self.old.schedule.first self.old.values
        }
        ensures children { Enters (λ it. it) (length children.now) self.new.schedule children.now }
        ensures waits { Waits self.old.schedule node (length children.now) self.new.schedule }
        ensures kept { IsPrefix self.old.values self.new.values }
    {
        self.values.truncate(self.schedule.first);
        self.schedule.open(node, children);
    }

    /// Enters another node, whose result is the current one's.
    #[inline]
    pub fn redo(&mut self, node: T)
    where
        R: Drop,
        ensures schedule { Replaces self.old.schedule node self.new.schedule }
        ensures values {
            self.new.values ≡ take self.old.schedule.first self.old.values
        }
        ensures kept { IsPrefix self.old.values self.new.values }
    {
        self.values.truncate(self.schedule.first);
        self.schedule.redo(node);
    }

    /// The results of the children of the node that is being left.
    #[inline]
    pub fn results(&self) -> &[R]
        ensures { result.now ≡ drop self.now.schedule.first self.now.values }
    {
        &self.values.as_slice()[self.schedule.first..]
    }

    /// Gives the current node its result, which replaces its children's.
    #[inline]
    pub fn finish(&mut self, value: R)
    where
        R: Drop,
        ensures schedule { Finishes self.old.schedule self.new.schedule }
        ensures values {
            self.new.values ≡ take self.old.schedule.first self.old.values ++ [ value ]
        }
        ensures kept { IsPrefixAnd self.old.values self.new.values value }
    {
        self.values.truncate(self.schedule.first);
        self.values.push(value);
        self.schedule.finish(self.values.len());
    }

    /// Like `results`, but moves them out.
    #[inline]
    pub fn take_results(&mut self) -> Vec<R>
        requires { self.old.schedule.stage ≡ Stage.Leaving }
        ensures taken { result ≡ drop self.old.schedule.first self.old.values }
        ensures schedule { self.new.schedule ≡ self.old.schedule }
        ensures values {
            self.new.values ≡ take self.old.schedule.first self.old.values
        }
        ensures kept { IsPrefix self.old.values self.new.values }
    {
        self.values.split_off(self.schedule.first)
    }

    /// Moves the last of `results` out.
    #[inline]
    pub fn pop_result(&mut self) -> Option<R>
        requires { self.old.schedule.stage ≡ Stage.Leaving }
        ensures items { self.old.values ≡ self.new.values ++ option_to_list result }
        ensures variant { IsSome result ↔ (self.old.schedule.first < length self.old.values) }
        ensures schedule { self.new.schedule ≡ self.old.schedule }
        ensures kept { IsPrefix self.old.values self.new.values }
    {
        if self.values.len() == self.schedule.first {
            return None;
        }
        self.values.pop()
    }

    #[inline]
    pub fn into_result(self) -> R
    where
        R: Drop,
        requires { self.schedule.stage ≡ Stage.Done }
        ensures { self.values ≡ [ result ] }
    {
        let OwnedPostorder {
            schedule: _,
            mut values,
        } = self;
        values.pop().unwrap()
    }
}

impl<A: Copy, B: Copy, R> OwnedPostorder<(A, B), R> {
    /// Like `open`, and see [`crate::Preorder::enter_pairs`].
    #[inline]
    pub fn open_pairs(&mut self, node: (A, B), left: &[A], right: &[B])
    where
        R: Drop,
        ensures schedule {
            Opens self.old.schedule
              (zip left.now right.now ++ node ∷ self.old.schedule.waiting)
              (length (zip left.now right.now))
              self.new.schedule
        }
        ensures values {
            self.new.values ≡ take self.old.schedule.first self.old.values
        }
        ensures left {
            Enters
              (λ it. it.0)
              (min (length left.now) (length right.now))
              self.new.schedule left.now
        }
        ensures right {
            Enters
              (λ it. it.1)
              (min (length left.now) (length right.now))
              self.new.schedule right.now
        }
        ensures waits {
            Waits self.old.schedule node
              (min (length left.now) (length right.now))
              self.new.schedule
        }
        ensures kept { IsPrefix self.old.values self.new.values }
    {
        self.values.truncate(self.schedule.first);
        self.schedule.open_pairs(node, left, right);
    }

    /// Like `open`, and see [`crate::Preorder::enter_with`].
    #[inline]
    pub fn open_with(&mut self, node: (A, B), children: &[A], context: B)
    where
        R: Drop,
        ensures schedule {
            Opens self.old.schedule
              (map (λ child. (child, context)) children.now ++ node ∷ self.old.schedule.waiting)
              (length children.now)
              self.new.schedule
        }
        ensures values {
            self.new.values ≡ take self.old.schedule.first self.old.values
        }
        ensures children {
            Enters (λ it. it.0) (length children.now) self.new.schedule children.now
        }
        ensures context { EntersAlike (λ it. it.1) (length children.now) self.new.schedule context }
        ensures waits { Waits self.old.schedule node (length children.now) self.new.schedule }
        ensures kept { IsPrefix self.old.values self.new.values }
    {
        self.values.truncate(self.schedule.first);
        self.schedule.open_with(node, children, context);
    }
}

impl<'a, N, R> OwnedPostorder<&'a N, R> {
    /// Like `open`, and see [`crate::Preorder::enter_refs`].
    #[inline]
    pub fn open_refs(&mut self, node: &'a N, children: &'a [N])
    where
        R: Drop,
        ensures schedule {
            (waiting : _) × (map (λ it. it.now) waiting
              ≡ children.now ++ node.now ∷ map (λ it. it.now) self.old.schedule.waiting)
            × Opens self.old.schedule waiting (length children.now) self.new.schedule
        }
        ensures values {
            self.new.values ≡ take self.old.schedule.first self.old.values
        }
        ensures children {
            Enters (λ it. it.now) (length children.now) self.new.schedule children.now
        }
        ensures waits { Waits self.old.schedule node (length children.now) self.new.schedule }
        ensures kept { IsPrefix self.old.values self.new.values }
    {
        self.values.truncate(self.schedule.first);
        self.schedule.open_refs(node, children);
    }
}
