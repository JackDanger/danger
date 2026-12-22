// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Collections whose keys need no laws. They are proved safe.
//! Only their constructors, `len` and `is_empty` have contracts, which give the length.
//!
//! A map or a set wraps a tree or a table that is safe whatever it holds, and finds positions for itself.
//! `from_native` and `into_native` convert.

mod binary_heap;
pub mod btree_map;
mod btree_set;
mod extremes;
mod hash_map;
mod hash_set;
mod queries;
mod set_operations;

pub use binary_heap::{BinaryHeap, PeekMut};
pub use btree_map::BTreeMap;
pub use btree_set::{BTreeSet, ExtractIf as OrderedSetExtractIf};
pub use crate::collections::hash_map::loose::{Entry, ExtractIf, OccupiedEntry, VacantEntry};
pub use hash_map::HashMap;
pub use hash_set::{ExtractIf as SetExtractIf, HashSet};
pub use queries::{LooseBoundedBy, LooseComparable, LooseEquivalent};
pub use set_operations::{Merged, Selected};
