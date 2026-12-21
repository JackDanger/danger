// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keys whose clones may be out of order.

use std::clone::ExactClone;
use std::collections::BTreeSet;

#[derive(Drop, PartialEq, Eq, PartialOrd, Ord)]
pub struct Flipped(u8);

impl Clone for Flipped {
    fn clone(&self) -> Flipped {
        Flipped(!self.0)
    }
}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key(Flipped);

// Limit: Cloning a collection whose keys aren't known to equal their clones.
// Error: whose key has a written `Clone` with no `ghost exact`
pub fn written(set: &BTreeSet<Key>) -> BTreeSet<Key> {
    set.clone()
}

// Limit: Cloning a collection whose keys aren't known to equal their clones.
// Error: whose generic key lacks the bound `ExactClone`
pub fn generic<K: Ord + Clone>(set: &BTreeSet<K>) -> BTreeSet<K> {
    set.clone()
}

// Limit: Cloning a collection whose keys aren't known to equal their clones.
// Error: or has `None` for it
pub mod inexact {
    use std::collections::BTreeSet;

    #[derive(Drop, PartialEq, Eq, PartialOrd, Ord)]
    pub struct Key(u8);

    impl Clone for Key {
        ghost exact = { None };

        fn clone(&self) -> Key {
            Key(!self.0)
        }
    }

    pub fn case(set: &BTreeSet<Key>) -> BTreeSet<Key> {
        set.clone()
    }
}

pub trait Loose: Ord + Clone {}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord)]
pub struct Bounded<K: Loose>(K);

// Limit: Cloning a collection whose keys aren't known to equal their clones.
// Error: whose generic key lacks the bound `ExactClone`
pub fn by_subtrait<K: Loose>(set: &BTreeSet<Bounded<K>>) -> BTreeSet<Bounded<K>> {
    set.clone()
}

pub trait Snapshot {
    fn take<K: Ord + Clone + ExactClone>(&self, set: &BTreeSet<K>) -> BTreeSet<K>;
}

// Limit: Cloning a collection whose keys aren't known to equal their clones.
// Error: whose key has a written `Clone` with no `ghost exact`
pub fn through_bound<S: Snapshot>(snapshot: &S, set: &BTreeSet<Key>) -> BTreeSet<Key> {
    snapshot.take(set)
}

// Limit: Giving a bound's generic method a type that is keyed by one of the method's own bounds, if that trait keeps its default members there.
// Error: keyed by one of its own bounds
pub mod keyed_by_defaults {
    use std::ops::Deref;

    pub struct Byte(u8);

    impl Deref for Byte {
        type Target = u8;

        ghost deref_gives = { λ it target. target ≡ it.field-0 };

        fn deref(&self) -> &u8 {
            &self.0
        }
    }

    #[keyed_by(Deref)]
    pub struct Held<P: Deref<Target = u8>> {
        pointer: P,
        copy: u8,

        ghost same: { P-Deref.deref_gives pointer copy },
    }

    pub trait Visit {
        fn visit<P: Deref<Target = u8>>(&self, held: &Held<P>);
    }

    pub fn case<V: Visit>(visitor: &V, held: &Held<Byte>) {
        visitor.visit(held)
    }
}
