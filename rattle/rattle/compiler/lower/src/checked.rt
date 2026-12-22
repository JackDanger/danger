// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Indexing and arithmetic, with clauses in the words of the specs.

ghost { from native.List use get_elem? as slice_get, set };

#[inline]
pub(crate) fn nth<T: Copy>(entries: &[T], index: usize) -> T
    requires { index < length entries.now }
    ensures { slice_get entries.now index ≡ Some result }
{
    entries[index]
}

#[inline]
pub(crate) fn put<T: Drop>(entries: &mut Vec<T>, index: usize, entry: T)
    requires { index < length entries.old }
    ensures in_range { index < length entries.old }
    ensures value { entries.new ≡ set entries.old index entry }
{
    entries[index] = entry;
}

#[inline]
pub(crate) fn exchange<T: Drop>(entries: &mut Vec<T>, index: usize, entry: T) -> T
    requires { index < length entries.old }
    ensures taken { slice_get entries.old index ≡ Some result }
    ensures value { entries.new ≡ set entries.old index entry }
{
    std::mem::replace(&mut entries[index], entry)
}

#[inline]
pub(crate) fn before<T>(entries: &[T], index: usize) -> &[T]
    requires { index ≤ length entries.now }
    ensures in_range { index ≤ length entries.now }
    ensures value { result.now ≡ take index entries.now }
{
    &entries[..index]
}

#[inline]
pub(crate) fn after<T>(entries: &[T], count: usize) -> &[T]
    requires { count ≤ length entries.now }
    ensures in_range { count ≤ length entries.now }
    ensures value { result.now ≡ drop count entries.now }
{
    &entries[count..]
}

pub(crate) fn append<T: Copy>(entries: &mut Vec<T>, more: &[T])
    ensures { entries.new ≡ entries.old ++ more.now }
{
    for entry in more {
        entries.push(*entry);
    }
}

#[inline]
pub(crate) fn plus(left: u32, right: u32) -> u32
    requires { left + right ≤ 4294967295 }
    ensures { result ≡ left + right }
{
    left + right
}

#[inline]
pub(crate) fn to_u32(count: usize) -> u32
    ensures { result ≡ count }
{
    base::checked::to_u32(count)
}
