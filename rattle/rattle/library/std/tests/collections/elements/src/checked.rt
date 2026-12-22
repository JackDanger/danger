// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! These check their bounds as they run, so a caller learns that they held.

#![dialect(Rust)]

#[partial]
fn after<T>(items: &[T], start: usize) -> &[T]
    ensures fits { start ≤ length items.now }
    ensures rest { result.now ≡ drop start items.now }
{
    &items[start..]
}

#[partial]
fn halves<T>(items: &[T], middle: usize) -> (&[T], &[T])
    ensures fits { length result.0.now ≡ middle }
    ensures whole { result.0.now ++ result.1.now ≡ items.now }
{
    items.split_at(middle)
}

#[partial]
fn clear_after(items: &mut [u8], middle: usize)
    ensures { items.new ≡ take middle items.old ++ specs.set (drop middle items.old) 0 0 }
{
    let (_front, rest) = items.split_at_mut(middle);
    rest[0] = 0;
}
