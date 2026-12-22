// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tree walks that keep their state on the heap, so that a deep tree needs no more stack.

use stack::Stack;

/// Visits borrowed nodes, each before its children.
pub(crate) struct Preorder<'t, T> {
    next: &'t [T],
    later: Stack<&'t [T]>,
}

/// A derive would bound every parameter.
impl<'t, T> Drop for Preorder<'t, T> {
    fn drop(&mut self);
}

impl<'t, T> Preorder<'t, T> {
    pub(crate) fn of(root: &'t T) -> Self {
        Self::of_all(std::slice::from_ref(root))
    }

    pub(crate) fn of_all(roots: &'t [T]) -> Self {
        Preorder {
            next: roots,
            later: Stack::new(),
        }
    }

    pub(crate) fn next(&mut self) -> Option<&'t T> {
        loop {
            if let [first, rest @ ..] = self.next {
                self.next = rest;
                return Some(first);
            }
            self.next = self.later.pop()?;
        }
    }

    /// Visits these next, in order. Leave it out to skip a node's children.
    pub(crate) fn enter(&mut self, children: &'t [T]) {
        if children.is_empty() {
            return;
        }
        if !self.next.is_empty() {
            self.later.push(self.next);
        }
        self.next = children;
    }
}

/// The same, for nodes that the walk owns.
#[derive(Drop)]
pub(crate) struct Pending<T>(Stack<T>);

impl<T: Drop> Pending<T> {
    pub(crate) fn of(root: T) -> Self {
        let mut pending = Pending(Stack::new());
        pending.enter_one(root);
        pending
    }

    pub(crate) fn next(&mut self) -> Option<T> {
        self.0.pop()
    }

    /// Visits it next.
    pub(crate) fn enter_one(&mut self, child: T) {
        self.0.push(child);
    }

    /// Visits these next, in order.
    pub(crate) fn enter(&mut self, mut children: Vec<T>) {
        while let Some(child) = children.pop() {
            self.enter_one(child);
        }
    }
}

/// What the owner of a `Fold` does next.
#[derive(Drop)]
pub(crate) enum Visit<T, W, V> {
    /// Answer with `value` or `after`.
    Enter(T),
    /// The same, now that the nodes it waited for have these values.
    Leave(W, Vec<V>),
    /// The root's value.
    Done(V),
}

#[derive(Drop)]
enum Job<T, W, V> {
    Enter(T),
    /// With the values of the node's earlier siblings.
    Leave(W, Vec<V>),
}

/// Computes a value `V` for each node `T` from those of its children. `W` is what a node keeps while it waits.
#[derive(Drop)]
pub(crate) struct Fold<T, W, V> {
    jobs: Stack<Job<T, W, V>>,
    /// Of the current node's earlier siblings.
    values: Vec<V>,
}

impl<T: Drop, W: Drop, V: Drop> Fold<T, W, V> {
    pub(crate) fn new() -> Self {
        Fold {
            jobs: Stack::new(),
            values: Vec::new(),
        }
    }

    /// The current node has this value.
    pub(crate) fn value(&mut self, value: V) -> Visit<T, W, V> {
        let Some(job) = self.jobs.pop() else {
            return Visit::Done(value);
        };
        self.values.push(value);
        match job {
            Job::Enter(node) => Visit::Enter(node),
            Job::Leave(waiting, outer) => Visit::Leave(
                waiting,
                std::mem::replace(&mut self.values, outer),
            ),
        }
    }

    /// The current node waits for the values of these, in order.
    pub(crate) fn after(&mut self, mut children: Vec<T>, waiting: W) -> Visit<T, W, V> {
        let Some(mut first) = children.pop() else {
            return Visit::Leave(waiting, Vec::new());
        };
        self.jobs
            .push(Job::Leave(waiting, std::mem::take(&mut self.values)));
        while let Some(earlier) = children.pop() {
            self.jobs
                .push(Job::Enter(std::mem::replace(&mut first, earlier)));
        }
        Visit::Enter(first)
    }

    /// Whether the current node is the root.
    pub(crate) fn is_at_root(&self) -> bool {
        self.jobs.is_empty()
    }

    /// The current node has failed. Gives the node that waits for it, which is now the current one.
    pub(crate) fn abandon(&mut self) -> Option<W> {
        loop {
            if let Job::Leave(waiting, outer) = self.jobs.pop()? {
                self.values = outer;
                return Some(waiting);
            }
        }
    }
}
