// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Headers that depend on when one of the language's own drops ends.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, FoldHasher};

/// The map's name keeps its hasher's `Drop`, which comes from `Copy`.
pub fn count(map: &HashMap<u64, u64, BuildHasherDefault<FoldHasher>>) -> usize {
    map.len()
}

pub fn one() -> usize {
    let mut map = HashMap::with_hasher(BuildHasherDefault::new());
    map.insert(1, 2);
    count(&map)
}

pub trait Holds {
    type Part: Drop;
}

pub struct Of<T>(T);

impl<T: Drop> Holds for Of<T> {
    type Part = T;
}

#[keyed_by(Holds)]
pub struct Ending<H: Holds> {
    part: H::Part,
    ghost ends: { (call : _) → H-Part-Drop.drop-total_if call part },
    ghost acts: { (call : _) (operation : _) → H-Part-Drop.drop-allows call part operation },
}

pub fn number(_it: &Ending<Of<u8>>) {}

pub fn borrow(_it: &Ending<Of<&'static mut String>>) {}

pub fn single(_it: &Ending<Of<(String,)>>) {}

pub fn pair<T: Drop>(_it: &Ending<Of<(T, u8)>>) {}

pub fn nested<T: Drop>(_it: &Ending<Of<[(T, String, [T; 2]); 3]>>) {}
