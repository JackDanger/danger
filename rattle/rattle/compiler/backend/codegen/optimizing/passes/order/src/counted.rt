// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// What counts from training say. A count is the number of bits of how often a block ran.

use crate::order::Part;

const OFTEN: u8 = 11;

const SOMETIMES: u8 = 8;

pub(crate) fn part(count: u8) -> Part {
    if count >= OFTEN {
        Part::Main
    } else if count >= SOMETIMES {
        Part::Aside
    } else if count > 0 {
        Part::Seldom
    } else {
        Part::Unseen
    }
}

/// Where an edge goes, and whether no other edge does.
#[derive(Clone, Copy)]
pub(crate) struct Way {
    pub count: u8,
    pub is_alone: bool,
}

/// How often a branch with this count took the first way. A block that others lead to tells less.
pub(crate) fn weight(count: u8, way: Way, other: Way) -> u8 {
    let most = way.count.min(count);
    if way.is_alone {
        most
    } else if !other.is_alone {
        most.saturating_sub(1)
    } else if other.count >= count {
        most.min(count.saturating_sub(2))
    } else {
        most
    }
}
