// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dialect's comparisons, which have no laws, what is built on them, and its locks and threads. `core`'s
//! module says how the usual names come to mean these.

pub mod borrow;
mod by_name;
pub mod collections;
mod halves;
mod lists;
mod mixed;
mod queues;
pub mod sync;
pub mod thread;

pub use core::lang::rust::{LooseEq, LooseHash, LooseOrd, LoosePartialEq, LoosePartialOrd};

pub mod names {
    pub use super::borrow::Borrow;
    pub use super::collections::{
        BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, PeekMut, btree_map,
    };
    pub use super::collections::{Entry, ExtractIf, OccupiedEntry, VacantEntry};
    pub use super::{sync, thread};
}

pub mod prelude {
    pub use super::lists::LooseSort;
}

/// The lawful versions, for a file in the dialect that is ready for them.
pub mod native {
    pub use crate::borrow::Borrow;
    pub use crate::collections::binary_heap::PeekMut;
    pub use crate::collections::hash_map::{Entry, ExtractIf, OccupiedEntry, VacantEntry};
    pub use crate::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, btree_map};
    pub use crate::{sync, thread};
    pub use core::cmp::{Eq, Ord, PartialEq, PartialOrd};
    pub use core::hash::Hash;
}
