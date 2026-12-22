// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps a module's terms small until antt asks for them. As trees, a crate's proofs take gigabytes.

use std::collections::HashSet;
use std::hash::BuildHasher;
use std::hash::Hash;
use std::hash::Hasher;
use std::hash::RandomState;
use std::mem;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;

use crate::term::Fields;
use crate::term::Preorder;
use crate::term::Snippet;
use crate::term::Term;

#[derive(Default)]
pub(crate) struct Packed {
    /// The term's nodes, each without its children, and as a rule once.
    nodes: Box<[Arc<Term>]>,
    /// An index into those for each node, in preorder.
    order: Order,
}

/// In the narrowest type that fits.
enum Order {
    Narrow(Box<[u8]>),
    Middle(Box<[u16]>),
    Wide(Box<[u32]>),
}

impl Order {
    fn new(indices: &[u32]) -> Order {
        match indices.iter().max().copied().unwrap_or_default() {
            0..=0xff => Order::Narrow(indices.iter().map(|&it| it as u8).collect()),
            0x100..=0xffff => Order::Middle(indices.iter().map(|&it| it as u16).collect()),
            _ => Order::Wide(indices.into()),
        }
    }

    fn len(&self) -> usize {
        match self {
            Order::Narrow(all) => all.len(),
            Order::Middle(all) => all.len(),
            Order::Wide(all) => all.len(),
        }
    }

    fn get(&self, position: usize) -> Option<u32> {
        match self {
            Order::Narrow(all) => all.get(position).map(|&it| it.into()),
            Order::Middle(all) => all.get(position).map(|&it| it.into()),
            Order::Wide(all) => all.get(position).copied(),
        }
    }

    fn to_vec(&self) -> Vec<u32> {
        match self {
            Order::Narrow(all) => all.iter().map(|&it| it.into()).collect(),
            Order::Middle(all) => all.iter().map(|&it| it.into()).collect(),
            Order::Wide(all) => all.to_vec(),
        }
    }
}

impl Default for Order {
    fn default() -> Order {
        Order::Narrow(Box::default())
    }
}

impl Packed {
    pub(crate) fn new(nodes: Vec<Arc<Term>>, order: &[u32]) -> Packed {
        let (nodes, order) = (nodes.into(), Order::new(order));
        Packed { nodes, order }
    }

    /// Without their repeats in the term.
    pub(crate) fn nodes(&self) -> impl Iterator<Item = &Term> {
        self.nodes.iter().map(|it| &**it)
    }

    pub(crate) fn unpack(&self) -> Term {
        let mut term = Preorder::default();
        for node in self.preorder() {
            term.push(node.clone());
        }
        term.finish()
    }

    pub(crate) fn tree(&self) -> Tree<'_> {
        let count = self.order.len();
        let mut ends = vec![count; count];
        for (start, node) in self.preorder().enumerate().rev() {
            let after = |child: usize| ends.get(child).copied().unwrap_or(count);
            ends[start] = (0..node.child_count()).fold(start + 1, |child, _| after(child));
        }
        Tree { packed: self, ends }
    }

    /// Gives each snippet another location id, and returns them.
    pub(crate) fn relocate_snippets(
        &mut self,
        mut relocate: impl FnMut(u32) -> u32,
    ) -> Vec<Snippet> {
        let mut moved = Vec::new();
        for node in &mut self.nodes {
            if let Term::Snippet(snippet) = &**node {
                let location_id = relocate(snippet.location_id);
                let snippet = Snippet {
                    location_id,
                    ..snippet.clone()
                };
                moved.push(snippet.clone());
                *node = Arc::new(Term::Snippet(snippet));
            }
        }
        moved
    }

    /// Hashes all but its snippets' location ids.
    pub(crate) fn hash_unplaced(&self, state: &mut impl Hasher) {
        self.nodes.len().hash(state);
        for node in &self.nodes {
            match &**node {
                Term::Snippet(Snippet {
                    text,
                    column,
                    location_id: _,
                    level,
                }) => (mem::discriminant(&**node), text, column, level).hash(state),
                other => other.hash(state),
            }
        }
        self.order.to_vec().hash(state);
    }

    /// In the order of its nodes.
    pub(crate) fn snippet_ids(&self) -> impl Iterator<Item = u32> {
        self.nodes.iter().filter_map(|node| match &**node {
            Term::Snippet(it) => Some(it.location_id),
            _ => None,
        })
    }

    /// The first node after its λs, without its children.
    pub(crate) fn after_lambdas(&self) -> Option<&Term> {
        self.preorder().find(|it| !matches!(it, Term::Lambda(..)))
    }

    pub(crate) fn preorder(&self) -> impl DoubleEndedIterator<Item = &Term> + ExactSizeIterator {
        (0..self.order.len()).map(|position| self.node_at(position))
    }

    /// It is `Term::Missing` past the last node.
    fn node_at(&self, position: usize) -> &Term {
        static MISSING: Term = Term::Missing;
        let index = self.order.get(position);
        index.map_or(&MISSING, |index| &self.nodes[index as usize])
    }
}

/// A packed term that can be walked in place.
pub(crate) struct Tree<'a> {
    packed: &'a Packed,
    /// For each node in preorder, the position after its last descendant.
    ends: Vec<usize>,
}

impl Tree<'_> {
    /// It is `Term::Missing` if some nodes are left over.
    pub(crate) fn root(&self) -> Subterm<'_> {
        let count = self.ends.len();
        let is_whole = self.ends.first() == Some(&count);
        Subterm {
            tree: self,
            start: if is_whole { 0 } else { count },
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Subterm<'a> {
    tree: &'a Tree<'a>,
    start: usize,
}

impl<'a> Subterm<'a> {
    /// Without its children. It is `Term::Missing` past the last node.
    pub(crate) fn node(self) -> &'a Term {
        self.tree.packed.node_at(self.start)
    }

    pub(crate) fn first_child(self) -> Subterm<'a> {
        let start = self.start + 1;
        Subterm { start, ..self }
    }

    pub(crate) fn second_child(self) -> Subterm<'a> {
        self.first_child().next_sibling()
    }

    fn next_sibling(self) -> Subterm<'a> {
        let start = self.tree.ends.get(self.start).copied();
        let start = start.unwrap_or(self.start);
        Subterm { start, ..self }
    }

    /// Its children, under the names of its node's fields.
    pub(crate) fn fields(self, Fields(names): &'a Fields) -> Named<'a> {
        let next = self.first_child();
        Named { names, next }
    }

    /// What is left after a type's Πs.
    pub(crate) fn codomain(mut self) -> Subterm<'a> {
        while let Term::Pi(..) | Term::InstancePi(..) = self.node() {
            self = self.second_child();
        }
        self
    }

    /// What it applies, or else itself.
    pub(crate) fn head(mut self) -> Subterm<'a> {
        while let Term::Apply(..) = self.node() {
            self = self.first_child();
        }
        self
    }

    /// Splits `λ a b. body` into its binders and its body.
    pub(crate) fn without_lambdas(mut self) -> (Vec<&'a str>, Subterm<'a>) {
        let mut binders = Vec::new();
        while let Term::Lambda(binder, _) = self.node() {
            binders.push(binder.as_str());
            self = self.first_child();
        }
        (binders, self)
    }
}

/// The fields that a walk has yet to visit.
pub(crate) struct Named<'a> {
    names: &'a [(String, Term)],
    next: Subterm<'a>,
}

impl<'a> Iterator for Named<'a> {
    type Item = (&'a str, Subterm<'a>);

    fn next(&mut self) -> Option<Self::Item> {
        let ((name, _), later) = self.names.split_first()?;
        let term = self.next;
        (self.names, self.next) = (later, term.next_sibling());
        Some((name, term))
    }
}

/// With this many locks, threads seldom wait for each other.
const SHARDS: usize = 64;

/// One copy of each value. A clone has the same copies, and another thread may add to them.
pub(crate) struct Shared<T>(Arc<Shards<T>>);

struct Shards<T> {
    chooser: RandomState,
    sets: [Mutex<HashSet<Arc<T>>>; SHARDS],
}

impl<T: Eq + Hash> Shared<T> {
    pub(crate) fn share(&self, value: T) -> Arc<T> {
        let shard = self.0.chooser.hash_one(&value) as usize % SHARDS;
        let set = self.0.sets[shard].lock();
        let mut set = set.unwrap_or_else(PoisonError::into_inner);

        if let Some(known) = set.get(&value) {
            return known.clone();
        }
        let new = Arc::new(value);
        set.insert(new.clone());
        new
    }
}

impl<T> Default for Shared<T> {
    fn default() -> Self {
        Shared(Arc::new(Shards {
            chooser: RandomState::new(),
            sets: std::array::from_fn(|_| Mutex::default()),
        }))
    }
}

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self {
        Shared(self.0.clone())
    }
}

/// The definitions that hold its values hash them.
impl<T> Hash for Shared<T> {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}
