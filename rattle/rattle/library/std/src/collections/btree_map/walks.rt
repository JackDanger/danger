// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moving a tree's entries out, from both ends.

ghost { from Rattle.std.specs.Collections.Nodes.Merge use StaysSmall };

use super::node::Node;
use super::row::{Row, Taking};
use crate::boxed::Box;
use crate::vec;
use core::marker::Model;
use core::mem::{self, needs_drop};

/// It takes the tree apart from each end, a leaf at a time.
#[derive(Drop)]
pub(crate) struct IntoEntries<K, V> {
    front: Taking<K, V>,
    /// The root, unless that was a leaf. It is boxed so that a loop can keep the other fields in registers.
    rest: Option<Box<Remains<K, V>>>,
    back: Taking<K, V>,
    len: usize,
}

impl<K, V> Model for IntoEntries<K, V> {
    ghost Value = { specs.counted.Counted (K × V) };
    ghost IntoEntries = {
        λ front rest back len. record { left = front ++ (specs.nodes.in_root rest ++ back); len = len }
    };
}

impl<K, V> IntoEntries<K, V> {
    #[inline]
    pub(super) fn new(root: Node<K, V>, len: usize) -> IntoEntries<K, V>
        ensures { (result.left ≡ root.all) × (result.len ≡ len) }
    {
        if root.children.len() == 0 {
            let Node { entries, children } = root;
            children.destroy_empty();
            return IntoEntries {
                front: Taking::new(entries),
                rest: None,
                back: Taking::empty(),
                len,
            };
        }
        IntoEntries {
            front: Taking::empty(),
            rest: Some(Box::new(Remains { root })),
            back: Taking::empty(),
            len,
        }
    }

    pub(crate) fn len(&self) -> usize
        ensures { result ≡ self.now.len }
    {
        self.len
    }
}

impl<K: Drop, V: Drop> IntoEntries<K, V> {
    /// Every entry comes by way of `front`, so an optimizer can read a large one where it is.
    #[inline(always)]
    pub(crate) fn next(&mut self) -> Option<(K, V)>
        ensures { specs.counted.WhileExact specs.iter.YieldsFirst self.old result self.new }
    {
        loop {
            if !self.front.is_empty() {
                self.len = self.len.wrapping_sub(1);
                return self.front.take_first();
            }
            if self.len == 0 {
                return None;
            }
            if let Some(rest) = &mut self.rest {
                self.front = rest.first_run(self.front.take_all());
            }
            if self.front.is_empty() {
                if self.back.is_empty() {
                    return None;
                }
                mem::swap(&mut self.front, &mut self.back);
            }
        }
    }

    #[inline(always)]
    pub(crate) fn next_back(&mut self) -> Option<(K, V)>
        ensures { specs.counted.WhileExact specs.iter.YieldsLast self.old result self.new }
    {
        loop {
            if !self.back.is_empty() {
                self.len = self.len.wrapping_sub(1);
                return self.back.take_last();
            }
            if self.len == 0 {
                return None;
            }
            if let Some(rest) = &mut self.rest {
                self.back = rest.last_run(self.back.take_all());
            }
            if self.back.is_empty() {
                if self.front.is_empty() {
                    return None;
                }
                mem::swap(&mut self.front, &mut self.back);
            }
        }
    }
}

/// A tree that has lost parts at its ends. It drops its entries in the order of their keys.
struct Remains<K, V> {
    root: Node<K, V>,
}

impl<K, V> Model for Remains<K, V> {
    ghost Value = { specs.nodes.Node K V };
    ghost Remains = { λ root. root };
}

unsafe impl<#[may_dangle] K: Drop, #[may_dangle] V: Drop> Drop for Remains<K, V> {
    fn drop(&mut self) {
        if needs_drop::<K>() || needs_drop::<V>() {
            self.root.clear();
        }
    }
}

/// Each is given the row of the latest run, now empty, and returns the next.
impl<K: Drop, V: Drop> Remains<K, V> {
    #[inline(never)]
    fn first_run(&mut self, mut run: Row<K, V>) -> Taking<K, V>
        requires { run ≡ [] }
        ensures { self.old.all ≡ result ++ self.new.all }
        ensures ends { length result ≡ 0 → self.new.all ≡ [] }
    {
        take_first(&mut self.root, &mut run);
        Taking::new(run)
    }

    #[inline(never)]
    fn last_run(&mut self, mut run: Row<K, V>) -> Taking<K, V>
        requires { run ≡ [] }
        ensures { self.old.all ≡ self.new.all ++ result }
        ensures ends { length result ≡ 0 → self.new.all ≡ [] }
    {
        take_last(&mut self.root, &mut run);
        Taking::new(run)
    }
}

/// Moves the first leaf to `run`, or else the entry that has come to be first.
pub(super) fn take_first<K: Drop, V: Drop>(node: &mut Node<K, V>, run: &mut Row<K, V>)
    requires { run.old ≡ [] }
    ensures { node.old.all ≡ run.new ++ node.new.all }
    ensures ends { length run.new ≡ 0 → node.new.all ≡ [] }
    ensures small { StaysSmall node run.new }
{
    if node.children.len() == 0 {
        return take_leaf(&mut node.entries, run);
    }
    take_first(vec::at_mut(&mut node.children, 0), run);
    if run.len() > 0 || node.entries.len() == 0 {
        return;
    }
    node.children.remove(0);
    run.push(unsafe { node.entries.pop_first().unwrap_unchecked() });
}

fn take_last<K: Drop, V: Drop>(node: &mut Node<K, V>, run: &mut Row<K, V>)
    requires { run.old ≡ [] }
    ensures { node.old.all ≡ node.new.all ++ run.new }
    ensures ends { length run.new ≡ 0 → node.new.all ≡ [] }
{
    if node.children.len() == 0 {
        return take_leaf(&mut node.entries, run);
    }
    let index = node.entries.len();
    if index < node.children.len() {
        take_last(vec::at_mut(&mut node.children, index), run);
        if run.len() > 0 {
            return;
        }
        node.children.truncate(index);
    }
    let Some(entry) = node.entries.pop_last() else {
        return
    };
    run.push(entry);
}

/// If the leaf is empty, `run` keeps its block, for the entry beside the leaf.
#[inline]
fn take_leaf<K, V>(leaf: &mut Row<K, V>, run: &mut Row<K, V>)
    requires { run.old ≡ [] }
    ensures { (run.new ≡ leaf.old) × (leaf.new ≡ []) }
{
    if leaf.len() > 0 {
        mem::swap(leaf, run);
    }
}
