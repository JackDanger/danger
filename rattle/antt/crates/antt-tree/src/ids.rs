// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers that all parts share. They are numbers of one run: no verdict or term may hang on their order, and no key of the cache holds
//! them.

use crate::bytes::{bytes_enum, bytes_struct};
pub use crate::syntax::{Item, Place};

/// The wire's three tables of items, in the order of their numbers there.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Table {
    Def,
    Data,
    Record,
}

/// A kernel item by its id on the wire.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Ref(pub Table, pub u32);

/// A sort of a data declaration.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Sort {
    pub data: u32,
    pub sort: u32,
}

/// A constructor, numbered through its declaration.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Con {
    pub data: u32,
    pub con: u32,
}

/// As on the wire: the largest of `n` and each parameter plus its offset. Parameters ascend.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Level {
    pub n: u64,
    pub params: Vec<(u32, u64)>,
}

bytes_enum!(Table { 0 Def, 1 Data, 2 Record });
bytes_struct!(Ref(a, b));
bytes_struct!(Sort { data, sort });
bytes_struct!(Con { data, con });
bytes_struct!(Level { n, params });
