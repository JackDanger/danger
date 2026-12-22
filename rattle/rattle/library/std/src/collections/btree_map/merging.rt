// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adding many entries to a map at once.

ghost { from Rattle.std.specs.Collections.BTree use Ascends };
ghost {
  from Rattle.std.specs.Collections.Nodes.Merge use
    Compares, Extends, Grows, HasShortRuns, Inserts, IsReady, IsSubtree, Meet, Reaches, StaysSmall,
    built, left
};
ghost { from Rattle.std.specs.Collections.Nodes.Raw use IsValid };

use super::RawMap;
use super::building::{Builder, LONG};
use super::node::{HALF, MOST, Node};
use super::row::{Row, Taking};
use super::walks::take_first;
use crate::alloc::sum;
use crate::collections::ord_key::Order;
use core::marker::Model;
use core::mem::{self, size_of};

/// So few entries are never worth a merge.
const FEW: usize = 8;

/// New keys that all precede the map's take its leaves, if there is one of them for this many of its own.
const SHARE: usize = 8;

/// Moving an entry of up to this many bytes costs little.
const CHEAP: usize = 32;

/// More insertions than any map has entries.
const ENDLESS: usize = !0 / 2;

impl<K: Drop, V: Drop> RawMap<K, V> {
    /// Takes all of the other's entries. Of equal keys, this map's stays and gets the other's value.
    #[inline]
    pub(crate) fn append_by<O: Order<K>>(&mut self, other: &mut RawMap<K, V>, order: O)
        ensures empties { (other.new.entries ≡ []) × ((cmp : _) → IsValid cmp other.new) }
        ensures inserts {
            (cmp : _) → Compares O-Order.gives cmp → IsValid cmp other.old
            → Inserts cmp self.old self.new other.old.entries
        }
    {
        let (ours, theirs) = (self.len(), other.len());
        if theirs == 0 {
            return;
        }
        if ours == 0 {
            return mem::swap(self, other);
        }
        if should_join(ours, theirs) && self.precedes(other, order) {
            return self.join(other);
        }
        if theirs > FEW.max(ours / SHARE) && other.precedes(self, order) {
            mem::swap(self, other);
            return self.join(other);
        }
        self.interleave(&mut Source::new(other), theirs, order);
    }

    #[inline]
    fn precedes<O: Order<K>>(&self, other: &RawMap<K, V>, order: O) -> bool
        ensures {
            result ≡ true → (cmp : _) → Compares O-Order.gives cmp
            → Ascends cmp self.now.entries → Ascends cmp other.now.entries
            → Ascends cmp (self.now.entries ++ other.now.entries)
        }
    {
        let Some(last) = self.last_key_value() else {
            return true
        };
        let Some(first) = other.first_key_value() else {
            return true
        };
        order.compare(last.0, first.0).is_lt()
    }

    /// Moves the other's entries to the end.
    fn join(&mut self, other: &mut RawMap<K, V>)
        ensures value { Extends self.old self.new other.old.entries }
        ensures empties { (other.new.entries ≡ []) × ((cmp : _) → IsValid cmp other.new) }
    {
        let first = other.pop_first();
        let tree = mem::replace(other, RawMap::new()).into_root();
        if let Some(before) = first {
            self.push_tree(before, tree);
        }
    }

    /// Adds an entry at the end, and then a tree's. A leaf comes whole, unless it or its neighbor is small.
    fn push_tree(&mut self, mut before: (K, V), tree: Node<K, V>)
        requires { IsSubtree tree }
        ensures { Extends self.old self.new (before ∷ tree.all) }
    {
        let Node {
            mut entries,
            mut children,
        } = tree;
        while !children.is_empty() {
            self.push_tree(before, children.remove(0));
            let Some(next) = entries.pop_first() else {
                return
            };
            before = next;
        }
        self.push_leaf(before, entries);
    }

    /// Inserts each entry while that is cheap, and merges the rest. A wrong `count` costs only time and room.
    #[inline]
    fn interleave<O: Order<K>>(&mut self, new: &mut Source<K, V>, count: usize, order: O)
        requires { length (left new.old) < 2 ^ 63 × HasShortRuns new.old }
        ensures { (cmp : _) → Compares O-Order.gives cmp → Inserts cmp self.old self.new (left new.old) }
    {
        let own = self.len();
        let mut patience = patience_for(own, count, size_of::<(K, V)>());
        while patience > 0 {
            let run = new.run();
            if run.is_empty() {
                return;
            }
            let Some((key, value)) = run.take_first() else {
                return
            };

            // No other entry moves for a key that is present, or for the last of its leaf.
            let is_cheap = self.insert_by(key, value, order).is_some()
                | self.insertions.was_at_back();
            // A cheap one earns two more. A branch on that would often be guessed wrong.
            patience = (patience - 1).wrapping_add(3 * is_cheap as usize);
        }
        self.merge_by(new, sum(own, count), order);
    }

    /// An entry goes straight from its slot to its new one, with no copy in a variable.
    #[inline(never)]
    fn merge_by<O: Order<K>>(&mut self, new: &mut Source<K, V>, expected: usize, order: O)
        requires { HasShortRuns new.old }
        ensures { (cmp : _) → Compares O-Order.gives cmp → Inserts cmp self.old self.new (left new.old) }
    {
        let mut all = Builder::new(expected);
        let mut old = Source::new(self);
        while advance(&mut all, &mut old, new, order) {}
        *self = all.finish();
    }
}

/// A join costs about as much as inserting a few entries, or less in a map that is one leaf.
#[inline]
fn should_join(ours: usize, theirs: usize) -> bool {
    theirs > FEW || (ours < MOST && theirs != 1)
}

/// How many costly insertions to make before a merge, which may move every entry of both maps. For a middling
/// share or a few large entries, a merge pays only if most of the keys are new, so the first insertions decide.
#[inline]
fn patience_for(ours: usize, theirs: usize, size: usize) -> usize {
    let plenty = if size > CHEAP {
        HALF.max(ours - ours / 3)
    } else {
        ours / 4
    };
    if theirs <= FEW {
        ENDLESS
    } else if theirs > plenty {
        0
    } else if theirs > FEW + ours / 6 {
        2
    } else {
        ENDLESS
    }
}

/// Moves some of the least entries of two trees. It returns false if both are empty.
#[inline]
fn advance<K: Drop, V: Drop, O: Order<K>>(
    all: &mut Builder<K, V>,
    old: &mut Source<K, V>,
    new: &mut Source<K, V>,
    order: O,
) -> bool
    requires { IsReady all.old × HasShortRuns old.old × HasShortRuns new.old }
    ensures grows { result ≡ true → Grows all.old all.new }
    ensures ends { result ≡ false → (all.new ≡ all.old) × (left old.old ≡ []) × (left new.old ≡ []) }
    ensures short { HasShortRuns old.new × HasShortRuns new.new }
    ensures merges {
        result ≡ true → (cmp : _) → Compares O-Order.gives cmp → (goal : _)
        → Reaches cmp goal (built all.old) (left old.old) (left new.old)
        → Reaches cmp goal (built all.new) (left old.new) (left new.new)
    }
{
    let (ours, theirs) = (old.run(), new.run());
    let run = if leads(ours, theirs, order) {
        if ours.is_empty() {
            return false;
        }
        ours.take_all()
    } else if leads(theirs, ours, order) {
        theirs.take_all()
    } else {
        all.merge(ours, theirs, order);
        return true;
    };
    all.append(run);
    true
}

/// Whether a whole run comes before the other. For a short one, that isn't worth a comparison.
#[inline]
fn leads<K, V, O: Order<K>>(run: &Taking<K, V>, other: &Taking<K, V>, order: O) -> bool
    ensures alone { result ≡ false → 0 < length other.now }
    ensures meets { result ≡ true → (cmp : _) → Compares O-Order.gives cmp → Meet cmp run.now other.now }
    ensures has_any { result ≡ true → 0 < length other.now → 0 < length run.now }
{
    if other.is_empty() {
        return true;
    }
    let len = run.len();
    if len < LONG {
        return false;
    }
    order.compare(run.key(len - 1), other.key(0)).is_lt()
}

/// A tree that is taken apart from its front. Unlike `IntoEntries`, it lends whole runs.
#[derive(Drop)]
struct Source<K, V> {
    run: Taking<K, V>,
    /// The root, unless that was a leaf.
    rest: Option<Node<K, V>>,
}

impl<K, V> Model for Source<K, V> {
    ghost Value = { specs.merge_nodes.Source K V };
    ghost Source = { λ run rest. record { run = run; rest = rest } };
}

impl<K: Drop, V: Drop> Source<K, V> {
    #[inline]
    fn new(map: &mut RawMap<K, V>) -> Self
        ensures value { left result ≡ map.old.entries }
        ensures short { HasShortRuns result }
        ensures empties { (map.new.entries ≡ []) × (map.new.len ≡ 0) }
    {
        if map.root.children.len() > 0 {
            return Source {
                run: Taking::empty(),
                rest: Some(mem::replace(map, RawMap::new()).into_root()),
            };
        }
        let leaf = mem::replace(&mut map.root.entries, Row::new());
        map.len = 0;
        Source {
            run: Taking::new(leaf),
            rest: None,
        }
    }

    /// Lends its first entries, and at least one if it has any.
    #[inline]
    fn run(&mut self) -> &mut Taking<K, V>
        ensures {
            (rest : _) × (left self.old ≡ result.old ++ rest) × (left self.new ≡ result.new ++ rest)
            × (length result.old ≡ 0 → rest ≡ [])
        }
        ensures short {
            HasShortRuns self.old
            → length result.old ≤ 63 × (length result.new ≤ length result.old → HasShortRuns self.new)
        }
    {
        if self.run.is_empty()
            && let Some(root) = &mut self.rest
        {
            refill(root, &mut self.run);
        }
        &mut self.run
    }
}

#[inline(never)]
fn refill<K: Drop, V: Drop>(root: &mut Node<K, V>, run: &mut Taking<K, V>)
    requires { run.old ≡ [] }
    ensures { root.old.all ≡ run.new ++ root.new.all }
    ensures ends { length run.new ≡ 0 → root.new.all ≡ [] }
    ensures small { StaysSmall root run.new }
{
    let mut row = run.take_all();
    take_first(root, &mut row);
    *run = Taking::new(row);
}
