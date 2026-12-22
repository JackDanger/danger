// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::Sort;
use crate::vec::Vec;
use core::cmp::Ordering;
use core::mem;

pub fn sort_by_keys<T, K, F, C>(items: &mut [T], mut key_of: F, mut compare: C)
where
    K: Drop,
    C: FnMut(&K, &K) -> Ordering + Unconditional + Drop,
    F: FnMut(&T) -> K + Drop,
    requires {
        (state : F) (x : T) (_ : specs.calls.Reaches F-FnMut.post key_of state) (_ : specs.sort.IsAmong items.old x)
        → F-FnMut.pre state (record { now = x })
    }
    ensures permutes { specs.sort.Permutes items }
    ensures moves { specs.sort.Moves items }
{
    let len = items.len();
    if len < 2 {
        return;
    }

    let mut sources = Vec::with_capacity(len);
    for index in 0..len {
        sources.push((key_of(&items[index]), index));
    }
    sources.sort_by(|left, right| compare(&left.0, &right.0));

    let sources = sources.as_mut_slice();
    for start in 0..len {
        turn_cycle(items, sources, start);
    }
}

/// Fills each place of the cycle from its source, and then makes it its own source. The earlier places are done, so
/// the cycle is no longer than what is left.
fn turn_cycle<T, K>(items: &mut [T], sources: &mut [(K, usize)], start: usize)
    requires { start < length items.old × (length sources.old ≡ length items.old) }
    requires within { specs.vec.All {0} sources.old λ it. it.1 < length items.old }
    ensures moves { specs.sort.Moves items }
    ensures within { specs.vec.All {0} sources.new λ it. it.1 < length items.old }
{
    let mut place = start;
    for _ in start..items.len() {
        let source = mem::replace(&mut sources[place].1, place);
        if source == start {
            return;
        }
        items.swap(place, source);
        place = source;
    }
}
