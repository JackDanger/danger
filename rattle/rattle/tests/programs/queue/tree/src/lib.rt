// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Trees that are updated in place, in parallel.

#![never_panics]

use core::mem::replace;
use tasks::{Queue, run};

#[derive(Drop)]
pub enum Tree<T> {
    Leaf,
    Node(T, Box<Tree<T>>, Box<Tree<T>>),
}

/// Updates a label, given the value from above it, and returns the value for its children.
pub type Step<T> = fn(&mut T, T) -> T;

/// The task splits `tree`, and ends before its children's values are known.
fn visit<'a, T: Clone + Drop + Send + 'a>(queue: &Queue<'a>, tree: &'a mut Tree<T>, above: T, step: Step<T>)
    ghost f: { T → T → T × T }
    requires are_scans { specs.AreScans T-decode step-fn f (specs.jobs Queue-ghosts) }
    requires computes { specs.Computes step-fn step f }
    requires never_panic { specs.NeverPanic T-Clone.clone-allows T-Drop.drop-allows }
    requires clones_equal { specs.IsEquality T-Clone.is_clone }
    ensures { specs.Drains (specs.jobs Queue-ghosts) queue.now → tree.new ≡ specs.scan f above tree.old }
{
    queue.spawn(move |queue|
        requires are_scans { specs.AreScans T-decode the-fn f (specs.jobs Queue-ghosts) }
        requires computes { specs.Computes the-fn step f }
        requires never_panic { specs.NeverPanic T-Clone.clone-allows T-Drop.drop-allows }
        requires clones_equal { specs.IsEquality T-Clone.is_clone }
        ensures { specs.Drains (specs.jobs Queue-ghosts) queue.now → tree.new ≡ specs.scan f above tree.old }
    {
        if let Tree::Node(label, left, right) = tree {
            let below = step(label, above);
            visit(queue, left, below.clone(), step);
            visit(queue, right, below, step);
        }
    });
}

pub fn scan<'a, T: Clone + Drop + Send + 'a>(tree: &'a mut Tree<T>, top: T, step: Step<T>)
    ghost f: { T → T → T × T }
    requires computes { specs.Computes step-fn step f }
    requires never_panic { specs.NeverPanic T-Clone.clone-allows T-Drop.drop-allows }
    requires clones_equal { specs.IsEquality T-Clone.is_clone }
    ensures { tree.new ≡ specs.scan f top tree.old }
{
    run(move |queue|
        requires are_scans { specs.AreScans T-decode the-fn f (specs.jobs Queue-ghosts) }
        requires computes { specs.Computes the-fn step f }
        requires never_panic { specs.NeverPanic T-Clone.clone-allows T-Drop.drop-allows }
        requires clones_equal { specs.IsEquality T-Clone.is_clone }
        ensures { specs.Drains (specs.jobs Queue-ghosts) queue.now → tree.new ≡ specs.scan f top tree.old }
    {
        visit(queue, tree, top, step)
    });
}

/// Gives each node its parent's label.
pub fn shift<'a, T: Clone + Drop + Send + 'a>(tree: &'a mut Tree<T>, top: T)
    requires never_panic { specs.NeverPanic T-Clone.clone-allows T-Drop.drop-allows }
    requires clones_equal { specs.IsEquality T-Clone.is_clone }
    ensures { tree.new ≡ specs.shift top tree.old }
{
    scan(tree, top, replace::<T>);
}
