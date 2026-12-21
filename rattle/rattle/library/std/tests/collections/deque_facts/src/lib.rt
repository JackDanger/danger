// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A queue that a function is given has a bounded length, and its elements have their type's facts.

ghost { from Rattle.alloc.specs.Vec use All };

use std::collections::VecDeque;

pub fn are_bytes(queue: &mut VecDeque<u8>)
    ensures { All {0} queue.new (λ it. it < 256) }
{}

/// Takes the plates from the top, and says whether one was left without a partner.
#[total]
pub fn clear_away<Plate: Drop>(pile: &mut VecDeque<Plate>) -> bool {
    let mut is_odd = false;
    while !pile.is_empty() {
        pile.pop_back();
        is_odd = !is_odd;
    }
    is_odd
}
