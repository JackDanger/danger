// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost {
  from Rattle.walk.specs.Postorder use
    AddsCount, Enters, EntersAlike, Finishes, IsPrefix, IsPrefixAnd, IsStart, IsStep, KeepsCounts,
    LeavesEnough, Matches, Opens, Replaces, Waits
};
ghost { from Rattle.walk.types use schedule-Stage as Stage };
ghost { from RattleLemmas.Lists use zip };
ghost { from std.List use map };

use crate::Step;
use crate::schedule::Schedule;
use base::SmallVec;

/// Makes each node's result from its children's.
///
/// ```text
/// let mut walk = Postorder::new(root);
/// loop {
///     match walk.step() {
///         Step::Enter(node) => walk.open(node, children(node)), // or `finish`, to skip them
///         Step::Leave(node) => walk.finish(combine(node, walk.results())),
///         Step::Done => return walk.result(),
///     }
/// }
/// ```
#[derive(Drop)]
pub struct Postorder<T: Copy, R: Copy> {
    schedule: Schedule<T>,
    /// The results that no parent has used yet.
    values: SmallVec<R>,
    ghost matches: { Matches schedule (length values) },
}

impl<T: Copy, R: Copy> Postorder<T, R> {
    #[inline(always)]
    pub fn new(root: T) -> Self
        ensures schedule { IsStart root result.schedule }
        ensures values { result.values ≡ [] }
        ensures counts { (least : _) → LeavesEnough least result.schedule (length result.values) }
    {
        Postorder {
            schedule: Schedule::new(root),
            values: SmallVec::new(),
        }
    }

    #[inline(always)]
    pub fn step(&self) -> Step<T>
        ensures { IsStep self.now.schedule result }
    {
        self.schedule.step()
    }

    /// Visits the children, and then leaves `node`, which may differ from the node that was entered.
    #[inline]
    pub fn open(&mut self, node: T, children: &[T])
        ensures schedule {
            Opens self.old.schedule
              (children.now ++ node ∷ self.old.schedule.waiting)
              (length children.now)
              self.new.schedule
        }
        ensures values { self.new.values ≡ take self.old.schedule.first self.old.values }
        ensures children { Enters (λ it. it) (length children.now) self.new.schedule children.now }
        ensures waits { Waits self.old.schedule node (length children.now) self.new.schedule }
        ensures kept { IsPrefix self.old.values self.new.values }
        ensures counts {
            AddsCount self.old.schedule self.new.schedule
              (length self.new.values)
              node
              (length children.now)
        }
    {
        self.values.truncate(self.schedule.first);
        self.schedule.open(node, children);
    }

    /// Enters another node, whose result is the current one's.
    #[inline]
    pub fn redo(&mut self, node: T)
        ensures schedule { Replaces self.old.schedule node self.new.schedule }
        ensures values { self.new.values ≡ take self.old.schedule.first self.old.values }
        ensures kept { IsPrefix self.old.values self.new.values }
        ensures counts { KeepsCounts self.old.schedule self.new.schedule (length self.new.values) }
    {
        self.values.truncate(self.schedule.first);
        self.schedule.redo(node);
    }

    /// The results of the children of the node that is being left.
    #[inline(always)]
    pub fn results(&self) -> &[R]
        ensures { result.now ≡ drop self.now.schedule.first self.now.values }
    {
        &self.values.as_slice()[self.schedule.first..]
    }

    /// Gives the current node its result, which replaces its children's.
    #[inline(always)]
    pub fn finish(&mut self, value: R)
        ensures schedule { Finishes self.old.schedule self.new.schedule }
        ensures values {
            self.new.values ≡ take self.old.schedule.first self.old.values ++ [ value ]
        }
        ensures kept { IsPrefixAnd self.old.values self.new.values value }
        ensures counts { KeepsCounts self.old.schedule self.new.schedule (length self.new.values) }
    {
        self.values.truncate(self.schedule.first);
        self.values.push(value);
        self.schedule.finish(self.values.len());
    }

    #[inline]
    pub fn result(&self) -> R
        requires { self.now.schedule.stage ≡ Stage.Done }
        ensures { self.now.values ≡ [ result ] }
    {
        self.values.as_slice()[0]
    }
}

impl<A: Copy, B: Copy, R: Copy> Postorder<(A, B), R> {
    /// Like `open`, and see [`crate::Preorder::enter_pairs`].
    #[inline]
    pub fn open_pairs(&mut self, node: (A, B), left: &[A], right: &[B])
        ensures schedule {
            Opens self.old.schedule
              (zip left.now right.now ++ node ∷ self.old.schedule.waiting)
              (length (zip left.now right.now))
              self.new.schedule
        }
        ensures values { self.new.values ≡ take self.old.schedule.first self.old.values }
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
        ensures schedule {
            Opens self.old.schedule
              (map (λ child. (child, context)) children.now ++ node ∷ self.old.schedule.waiting)
              (length children.now)
              self.new.schedule
        }
        ensures values { self.new.values ≡ take self.old.schedule.first self.old.values }
        ensures children {
            Enters (λ it. it.0) (length children.now) self.new.schedule children.now
        }
        ensures context { EntersAlike (λ it. it.1) (length children.now) self.new.schedule context }
        ensures waits { Waits self.old.schedule node (length children.now) self.new.schedule }
        ensures kept { IsPrefix self.old.values self.new.values }
        ensures counts {
            AddsCount self.old.schedule self.new.schedule
              (length self.new.values)
              node
              (length children.now)
        }
    {
        self.values.truncate(self.schedule.first);
        self.schedule.open_with(node, children, context);
    }
}

impl<'a, N, R: Copy> Postorder<&'a N, R> {
    /// Like `open`, and see [`crate::Preorder::enter_refs`].
    #[inline]
    pub fn open_refs(&mut self, node: &'a N, children: &'a [N])
        ensures schedule {
            (waiting : _) × (map (λ it. it.now) waiting
              ≡ children.now ++ node.now ∷ map (λ it. it.now) self.old.schedule.waiting)
            × Opens self.old.schedule waiting (length children.now) self.new.schedule
        }
        ensures values { self.new.values ≡ take self.old.schedule.first self.old.values }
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
