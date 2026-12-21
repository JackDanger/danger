// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The levels of one body.

use crate::solver::Solver;
use base::{ItemId, checked};
use body::{CalleeId, Place, Point, Variable};
use types::Level;

/// One occurrence of a type, whose parts have their levels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tree(u32);

impl Tree {
    /// It gives no level, and neither do its parts.
    pub const BARE: Tree = Tree(0);
}

#[derive(Drop)]
struct Node<L> {
    levels: Vec<L>,
    children: Vec<Tree>,
}

/// A callee's generic arguments.
#[derive(Drop)]
pub(crate) struct Call<L> {
    pub(crate) levels: Vec<L>,
    pub(crate) witness: Tree,
    pub(crate) terms: Vec<Tree>,
}

/// Its levels are `L`s, which may have unknowns until it is solved.
#[derive(Drop)]
pub struct Leveled<L> {
    nodes: Vec<Node<L>>,
    /// Each further level that a function can have.
    own: Vec<Level>,
    pub(crate) variables: Vec<Tree>,
    pub(crate) places: Vec<Tree>,
    pub(crate) witnesses: Vec<Tree>,
    pub(crate) calls: Vec<Call<L>>,
    pub(crate) result: Tree,
    pub(crate) poll: Tree,
    pub(crate) shared: Vec<Tree>,
    pub(crate) instances: Vec<(ItemId, Vec<L>)>,
}

pub type Solution = Leveled<Level>;

pub(crate) type Unsolved = Leveled<statements::Level>;

impl<L: Drop> Leveled<L> {
    /// It gives no level.
    pub fn bare() -> Self {
        let bare = Node {
            levels: Vec::new(),
            children: Vec::new(),
        };
        Leveled {
            nodes: vec![bare],
            own: every_level(),
            variables: Vec::new(),
            places: Vec::new(),
            witnesses: Vec::new(),
            calls: Vec::new(),
            result: Tree::BARE,
            poll: Tree::BARE,
            shared: Vec::new(),
            instances: Vec::new(),
        }
    }

    pub(crate) fn add(&mut self, levels: Vec<L>, children: Vec<Tree>) -> Tree {
        if levels.is_empty() && children.iter().all(|it| *it == Tree::BARE) {
            return Tree::BARE;
        }
        let tree = Tree(checked::to_u32(self.nodes.len()));
        self.nodes.push(Node { levels, children });
        tree
    }

    pub fn variable(&self, variable: Variable) -> Tree {
        tree_at(&self.variables, variable.index() as usize)
    }
}

impl Unsolved {
    /// There is none if a level is too large.
    pub(crate) fn solved(self, solver: &Solver) -> Option<Solution> {
        let Leveled {
            nodes,
            own,
            variables,
            places,
            witnesses,
            calls,
            result,
            poll,
            shared,
            instances,
        } = self;
        let mut solution = Leveled {
            nodes: Vec::new(),
            own,
            variables,
            places,
            witnesses,
            calls: Vec::new(),
            result,
            poll,
            shared,
            instances: Vec::new(),
        };

        for Node { levels, children } in nodes {
            let levels = solver.in_header(&levels)?;
            solution.nodes.push(Node { levels, children });
        }
        for Call {
            levels,
            witness,
            terms,
        } in calls {
            solution.calls.push(Call {
                levels: solver.in_header(&levels)?,
                witness,
                terms,
            });
        }
        for (id, levels) in &instances {
            let instance = (*id, solver.in_header(levels)?);
            if !solution.instances.contains(&instance) {
                solution.instances.push(instance);
            }
        }
        Some(solution)
    }
}

impl Solution {
    /// The function's first further levels.
    pub fn own(&self, count: usize) -> &[Level] {
        self.own.get(..count).unwrap_or(&self.own)
    }

    /// Those of its head.
    pub fn levels(&self, tree: Tree) -> &[Level] {
        match self.nodes.get(tree.0 as usize) {
            Some(node) => &node.levels,
            None => &[],
        }
    }

    pub fn child(&self, tree: Tree, index: usize) -> Tree {
        match self.nodes.get(tree.0 as usize) {
            Some(node) => tree_at(&node.children, index),
            None => Tree::BARE,
        }
    }

    pub fn place(&self, place: Place) -> Tree {
        tree_at(&self.places, place.index() as usize)
    }

    /// The witness that a statement names, apart from a callee's.
    pub fn witness(&self, point: Point) -> Tree {
        tree_at(&self.witnesses, point.index() as usize)
    }

    pub fn result(&self) -> Tree {
        self.result
    }

    /// A coroutine's `Poll<Output>`.
    pub fn poll(&self) -> Tree {
        self.poll
    }

    /// The type of a slot that some of its variables share.
    pub fn shared(&self, slot: usize) -> Tree {
        tree_at(&self.shared, slot)
    }

    /// A function's further levels. A method's start with its trait's.
    pub fn of_callee(&self, callee: CalleeId) -> &[Level] {
        match self.calls.get(callee.index() as usize) {
            Some(call) => &call.levels,
            None => &[],
        }
    }

    pub fn witness_of_callee(&self, callee: CalleeId) -> Tree {
        match self.calls.get(callee.index() as usize) {
            Some(call) => call.witness,
            None => Tree::BARE,
        }
    }

    pub fn term_of_callee(&self, callee: CalleeId, index: usize) -> Tree {
        match self.calls.get(callee.index() as usize) {
            Some(call) => tree_at(&call.terms, index),
            None => Tree::BARE,
        }
    }

    /// Each function, impl and type with further levels that the body uses, at each of its lists.
    pub fn instances(&self) -> &[(ItemId, Vec<Level>)] {
        &self.instances
    }
}

fn every_level() -> Vec<Level> {
    let mut all = Vec::new();
    for index in 0..limits::MAX_LEVELS {
        all.extend(Level::declared(index));
    }
    all
}

fn tree_at(trees: &[Tree], index: usize) -> Tree {
    trees.get(index).copied().unwrap_or(Tree::BARE)
}
