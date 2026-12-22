// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A range goes by its set's order, also if that has a name.

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::ops::Bound::{Excluded, Included};

impl PartialOrd for u16 as Down {
    fn partial_cmp(&self, other: &u16) -> Option<Ordering> {
        Some(Self::cmp(self, other))
    }
}

impl Ord for u16 as Down {
    fn cmp(&self, other: &u16) -> Ordering {
        u16::cmp(other, self)
    }
}

fn main() -> u8 {
    let mut set: BTreeSet<Down> = BTreeSet::new();
    for key in [1, 2, 3] {
        set.insert(key);
    }
    let found = set.range(3..1).count() + set.range(3..=1).count();
    (found + set.range((Excluded(3), Included(1))).count()) as u8
}
