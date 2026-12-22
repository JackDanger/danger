// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the iterators of `split.rt` cut a slice.

pub fn first_match<T, P>(items: &[T], matches: &mut P) -> Option<usize>
where
    P: FnMut(&T) -> bool + Unconditional,
    ensures { specs.splitting.first_match P-FnMut.post items.now matches.old result matches.new }
{
    let mut index = 0;
    while index < items.len() {
        if (*matches)(&items[index]) {
            return Some(index);
        }
        index += 1;
    }
    None
}

/// Among the first `count`.
pub fn last_match<T, P>(items: &[T], count: usize, matches: &mut P) -> Option<usize>
where
    P: FnMut(&T) -> bool + Unconditional,
    requires { count ≤ length items.now }
    ensures {
        specs.splitting.FindsLast (specs.splitting.OfElement P-FnMut.post items.now) true count
            matches.old result matches.new
    }
{
    let mut index = count;
    while index > 0 {
        index -= 1;
        if (*matches)(&items[index]) {
            return Some(index);
        }
    }
    None
}

// ---- A break is after an element that doesn't belong with the next.

pub fn first_break<T, P>(items: &[T], are_together: &mut P) -> Option<usize>
where
    P: FnMut(&T, &T) -> bool + Unconditional,
    ensures { specs.splitting.first_break P-FnMut.post items.now are_together.old result are_together.new }
{
    let pairs = items.len().saturating_sub(1);
    let mut index = 0;
    while index < pairs {
        if !(*are_together)(&items[index], &items[index + 1]) {
            return Some(index);
        }
        index += 1;
    }
    None
}

pub fn last_break<T, P>(items: &[T], are_together: &mut P) -> Option<usize>
where
    P: FnMut(&T, &T) -> bool + Unconditional,
    ensures { specs.splitting.last_break P-FnMut.post items.now are_together.old result are_together.new }
{
    let mut index = items.len().saturating_sub(1);
    while index > 0 {
        index -= 1;
        if !(*are_together)(&items[index], &items[index + 1]) {
            return Some(index);
        }
    }
    None
}

/// One loop, which doesn't branch on the answers.
#[partial]
pub fn count_groups<T, P>(items: &[T], are_together: &mut P) -> usize
where
    P: FnMut(&T, &T) -> bool + Unconditional,
    ensures {
        specs.iter.Folds
            (specs.splitting.Groups specs.splitting.shared true (specs.splitting.first_break P-FnMut.post))
            (specs.iter.Plain specs.results.Tallies)
            (record { rest = Some items; function = are_together.old }) tt 0 result
    }
{
    if items.is_empty() {
        return 0;
    }
    let pairs = items.len() - 1;
    let (mut index, mut breaks) = (0, 0);
    while index < pairs {
        breaks += !(*are_together)(&items[index], &items[index + 1]) as usize;
        index += 1;
    }
    breaks + 1
}

#[inline]
pub fn after_or(otherwise: usize, found: Option<usize>, len: usize) -> usize
    requires { (place : ℕ) → found ≡ Some place → place < len }
    ensures { result ≡ specs.splitting.after_or otherwise found }
{
    match found {
        Some(place) => place + 1,
        None => otherwise,
    }
}
