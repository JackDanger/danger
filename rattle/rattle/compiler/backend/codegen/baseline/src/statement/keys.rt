// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prepares the keys of a jump on an integer's value, whatever stands for its targets.

ghost { from Rattle.x64_backend.specs.Statements.Keys use EndsWithKey, IsRising, Replaces };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Sorting use IsNonDecreasingBy };
ghost { from RattleLemmas.Tests use Decides };

/// A table has at most this many entries for each key.
const MOST_ENTRIES_PER_KEY: u128 = 3;

/// The first case of each key, in the order of the keys.
pub fn rising<T: Copy>(cases: Vec<(u128, T)>) -> Vec<(u128, T)>
    ensures replaces { Replaces result cases }
    ensures rising { IsRising result }
{
    first_of_each_key(&sorted(cases))
}

/// The size of a table for this many keys from `first` to `last`, if they are dense and narrow.
pub fn table_entries(first: u128, last: u128, keys: usize) -> Option<u64>
    requires { first ≤ last }
    ensures { IfSome result λ count. (first + count ≡ last + 1) × (last < 2 ^ 64) }
{
    let gap = last - first;
    let is_narrow = last <= u64::MAX as u128 && gap < u64::MAX as u128;
    if is_narrow && gap / MOST_ENTRIES_PER_KEY < keys as u128 {
        Some(gap as u64 + 1)
    } else {
        None
    }
}

fn sorted<T: Copy>(cases: Vec<(u128, T)>) -> Vec<(u128, T)>
    ensures replaces { Replaces result cases }
    ensures sorted { IsNonDecreasingBy (λ case. case.0) result }
{
    let mut all = cases;
    all.sort_by_key(|case| case.0);
    all
}

fn first_of_each_key<T: Copy>(cases: &[(u128, T)]) -> Vec<(u128, T)>
    requires { IsNonDecreasingBy (λ case. case.0) cases.now }
    ensures replaces { Replaces result cases.now }
    ensures rising { IsRising result }
{
    let mut kept = Vec::with_capacity(cases.len());
    for case in cases {
        if !ends_with(&kept, case.0) {
            kept.push(*case);
        }
    }
    kept
}

fn ends_with<T>(cases: &[(u128, T)], key: u128) -> bool
    ensures { Decides result (EndsWithKey cases.now key) }
{
    match cases.last() {
        Some(last) => last.0 == key,
        None => false,
    }
}
