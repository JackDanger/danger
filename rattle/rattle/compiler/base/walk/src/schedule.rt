// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of a postorder walk's steps, apart from where it keeps its results.

ghost {
  from Rattle.walk.specs.Postorder use
    Advances, Enters, EntersAlike, Finishes, Fits, IsBalanced, IsSound, IsStart, IsStep, Matches,
    Opens, Replaces, Waits, are_nested, parents_before, unfinished
};
ghost { from Rattle.walk.specs.Preorder use IsRest };
ghost { from RattleLemmas.Lists use zip };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_or as slice_index_or };
ghost { from std.List use map };

use crate::Preorder;

/// What a postorder walk asks of its caller.
#[derive(Clone, Copy)]
pub enum Step<T> {
    /// Call `finish` with this node's result, `open` with its children, or `redo`.
    Enter(T),
    /// Its children have their `results`. Call one of the same three.
    Leave(T),
    /// The root has its result.
    Done,
}

#[derive(Clone, Copy)]
pub(crate) enum Stage {
    Entering,
    Leaving,
    Done,
}

/// A node that waits for its children, whose results start at `first`.
#[derive(Clone, Copy)]
pub(crate) struct Parent {
    first: usize,
    children: usize,
}

#[derive(Drop)]
pub(crate) struct Schedule<T: Copy> {
    node: T,
    stage: Stage,
    /// Where this node's result goes.
    pub(crate) first: usize,
    /// The nodes to enter or leave, in order.
    waiting: Preorder<T>,
    /// The innermost comes first.
    parents: Preorder<Parent>,
}

impl<T: Copy> Schedule<T> {
    #[inline(always)]
    pub(crate) fn new(root: T) -> Self
        ensures start { IsStart root result }
        ensures matches { Matches result 0 }
    {
        Schedule {
            node: root,
            stage: Stage::Entering,
            first: 0,
            waiting: Preorder::empty(),
            parents: Preorder::empty(),
        }
    }

    #[inline(always)]
    pub(crate) fn step(&self) -> Step<T>
        ensures { IsStep self.now result }
    {
        match self.stage {
            Stage::Entering => Step::Enter(self.node),
            Stage::Leaving => Step::Leave(self.node),
            Stage::Done => Step::Done,
        }
    }

    #[inline]
    pub(crate) fn redo(&mut self, node: T)
        requires { IsSound self.old }
        ensures replaces { Replaces self.old node self.new }
        ensures matches { Matches self.new self.old.first }
    {
        self.node = node;
        self.stage = Stage::Entering;
    }

    /// The node's result is now the last of `results`.
    #[inline(always)]
    pub(crate) fn finish(&mut self, results: usize)
        requires sound { IsSound self.old }
        requires last { results ≡ self.old.first + 1 }
        ensures finishes { Finishes self.old self.new }
        ensures matches { Matches self.new results }
    {
        self.advance(results);
    }

    #[inline]
    pub(crate) fn open(&mut self, node: T, children: &[T])
        requires { IsSound self.old }
        ensures opens {
            Opens self.old (children.now ++ node ∷ self.old.waiting) (length children.now) self.new
        }
        ensures matches { Matches self.new self.old.first }
        ensures children { Enters (λ it. it) (length children.now) self.new children.now }
        ensures waits { Waits self.old node (length children.now) self.new }
    {
        self.waiting.push(node);
        self.waiting.enter(children);
        self.descend(children.len());
    }

    /// The node and this many children have joined `waiting`.
    #[inline(always)]
    fn descend(&mut self, children: usize)
        requires nested { IsTrue (are_nested self.old.parents (self.old.first + 1)) }
        requires waiting {
            length self.old.waiting
            ≡ children + 1 + unfinished self.old.parents (self.old.first + 1)
        }
        ensures opens { Opens self.old self.old.waiting children self.new }
        ensures matches { Matches self.new self.old.first }
    {
        let first = self.first;
        self.parents.push(Parent { first, children });
        self.advance(first);
    }

    /// Moves to the next node, now that there are this many results.
    #[inline(always)]
    fn advance(&mut self, results: usize)
        requires { IsBalanced self.old.parents (length self.old.waiting) results }
        ensures advances {
            Advances self.old.node self.old.waiting self.old.parents results self.new
        }
        ensures matches { Matches self.new results }
    {
        let (stage, first) = next_stage(&mut self.parents, results);
        self.node = next_or(&mut self.waiting, self.node);
        self.stage = stage;
        self.first = first;
    }
}

impl<A: Copy, B: Copy> Schedule<(A, B)> {
    #[inline]
    pub(crate) fn open_pairs(&mut self, node: (A, B), left: &[A], right: &[B])
        requires { IsSound self.old }
        ensures opens {
            Opens self.old
              (zip left.now right.now ++ node ∷ self.old.waiting)
              (length (zip left.now right.now))
              self.new
        }
        ensures matches { Matches self.new self.old.first }
        ensures left {
            Enters (λ it. it.0) (min (length left.now) (length right.now)) self.new left.now
        }
        ensures right {
            Enters (λ it. it.1) (min (length left.now) (length right.now)) self.new right.now
        }
        ensures waits { Waits self.old node (min (length left.now) (length right.now)) self.new }
    {
        self.waiting.push(node);
        self.waiting.enter_pairs(left, right);
        self.descend(left.len().min(right.len()));
    }

    #[inline]
    pub(crate) fn open_with(&mut self, node: (A, B), children: &[A], context: B)
        requires { IsSound self.old }
        ensures opens {
            Opens self.old
              (map (λ child. (child, context)) children.now ++ node ∷ self.old.waiting)
              (length children.now)
              self.new
        }
        ensures matches { Matches self.new self.old.first }
        ensures children { Enters (λ it. it.0) (length children.now) self.new children.now }
        ensures context { EntersAlike (λ it. it.1) (length children.now) self.new context }
        ensures waits { Waits self.old node (length children.now) self.new }
    {
        self.waiting.push(node);
        self.waiting.enter_with(children, context);
        self.descend(children.len());
    }
}

impl<'a, N> Schedule<&'a N> {
    #[inline]
    pub(crate) fn open_refs(&mut self, node: &'a N, children: &'a [N])
        requires { IsSound self.old }
        ensures opens {
            (waiting : _) × (map (λ it. it.now) waiting
              ≡ children.now ++ node.now ∷ map (λ it. it.now) self.old.waiting)
            × Opens self.old waiting (length children.now) self.new
        }
        ensures matches { Matches self.new self.old.first }
        ensures children { Enters (λ it. it.now) (length children.now) self.new children.now }
        ensures waits { Waits self.old node (length children.now) self.new }
    {
        self.waiting.push(node);
        self.waiting.enter_refs(children);
        self.descend(children.len());
    }
}

#[inline(always)]
fn next_or<T: Copy>(waiting: &mut Preorder<T>, last: T) -> T
    ensures first { result ≡ slice_index_or waiting.old 0 last }
    ensures rest { IsRest waiting.old waiting.new }
{
    match waiting.next() {
        Some(node) => node,
        None => last,
    }
}

/// Also gives where the next node's result goes.
#[inline(always)]
fn next_stage(parents: &mut Preorder<Parent>, results: usize) -> (Stage, usize)
    requires { IsTrue (are_nested parents.old results) }
    ensures parents { parents.old ≡ parents_before result.0 result.1 results parents.new }
    ensures fits { Fits result.0 result.1 results }
    ensures balanced { IsBalanced parents.new (unfinished parents.old results - 1) (result.1 + 1) }
{
    let Some(parent) = parents.next() else {
        return (Stage::Done, 0);
    };
    if results - parent.first == parent.children {
        return (Stage::Leaving, parent.first);
    }
    parents.push(parent);
    (Stage::Entering, results)
}
