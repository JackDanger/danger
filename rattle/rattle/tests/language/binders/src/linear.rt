// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In plain Rattle, the bounds say what may be dropped.

#![dialect(Rattle)]

pub fn count<T>(list: &T) -> usize
where
    for<'a> &'a T: IntoIterator,
    for<'a> <&'a T as IntoIterator>::Item: Drop,
    for<'a> <&'a T as IntoIterator>::IntoIter: Drop,
{
    let mut count: usize = 0;
    for _ in list {
        count = count.wrapping_add(1);
    }
    count
}
