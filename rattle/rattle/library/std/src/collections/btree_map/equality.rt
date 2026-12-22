// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparing two maps for equality, a run at a time.

ghost { from Rattle.core.specs.Traits.Cmp use list_eq };
ghost { from Rattle.std.specs.Collections.Sides use Equates, paired };

use super::RawMap;
use super::leaves::FIRST;

impl<K, V> RawMap<K, V> {
    /// `are_equal` takes two keys, and then their values.
    #[inline]
    pub(crate) fn equals_by<F>(&self, other: &Self, are_equal: &F) -> bool
    where
        F: Fn(&K, &K, &V, &V) -> bool + Unconditional,
        ensures {
            (eq : _) → Equates (F-Fn.post are_equal.now) eq → result ≡ list_eq eq self.now.entries other.now.entries
        }
    {
        let mut left = self.len;
        if left != other.len {
            return false;
        }

        let (mut ours, mut our_gap) = self.end_run(FIRST);
        let (mut theirs, mut their_gap) = other.end_run(FIRST);
        while left > 0 {
            (ours, our_gap) = self.refilled(ours, our_gap);
            (theirs, their_gap) = other.refilled(theirs, their_gap);
            let count = ours.len().min(theirs.len());
            if !all_equal(ours.take(count), theirs.take(count), are_equal) {
                return false;
            }
            left -= count;
        }
        true
    }
}

/// It is apart so that its loop has few variables, which a build that isn't optimized then keeps in registers.
#[inline(never)]
fn all_equal<K, V, F>(ours: (&[K], &[V]), theirs: (&[K], &[V]), are_equal: &F) -> bool
where
    F: Fn(&K, &K, &V, &V) -> bool + Unconditional,
    requires {
        let count = length ours.0.now in
        (length theirs.0.now ≡ count) × count ≤ length ours.1.now × count ≤ length theirs.1.now
    }
    ensures { (eq : _) → Equates (F-Fn.post are_equal.now) eq → result ≡ list_eq eq (paired ours) (paired theirs) }
{
    let (mut index, count) = (0, ours.0.len());
    while index < count {
        if !are_equal(
            &ours.0[index],
            &theirs.0[index],
            &ours.1[index],
            &theirs.1[index],
        ) {
            return false;
        }
        index += 1;
    }
    true
}
