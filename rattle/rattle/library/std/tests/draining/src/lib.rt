// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total callers of what takes elements out of a vector or a heap.

ghost { from std.List use Mem };

use std::collections::BinaryHeap;
use std::collections::binary_heap::PeekMut;

#[total]
pub fn without_two(items: &mut Vec<u32>)
    requires { 2 ≤ length items.old }
    ensures { items.new ≡ drop 2 items.old }
{
    items.drain(..2);
}

#[total]
pub fn sum_of_all(items: &mut Vec<u32>) -> u32 {
    items.drain(..).fold(0, |sum, item| sum.wrapping_add(item))
}

#[total]
pub fn with_first_replaced(items: &mut Vec<u32>, others: Vec<u32>)
    requires { 1 ≤ length items.old }
    ensures { items.new ≡ others ++ drop 1 items.old }
{
    items.splice(..1, others);
}

#[total]
pub fn greatest_of(heap: &mut BinaryHeap<u32>) -> Option<u32>
    ensures { (top x : ℕ) → result ≡ Some top → Mem x heap.old → x ≤ top }
{
    let greatest = heap.peek_mut()?;
    Some(PeekMut::pop(greatest))
}

#[total]
pub fn with_greatest_cleared(heap: &mut BinaryHeap<u32>)
    ensures { length heap.new ≡ length heap.old }
{
    if let Some(mut greatest) = heap.peek_mut() {
        *greatest = 0;
    }
}

#[total]
pub fn as_heap(items: Vec<u32>) -> BinaryHeap<u32>
    ensures { length result ≡ length items }
{
    BinaryHeap::from(items)
}

#[total]
pub fn sum_of_heap(heap: &mut BinaryHeap<u32>) -> u32 {
    // Reading a length tells a proof that it is finite.
    let _len = heap.len();
    heap.drain().fold(0, |sum, item| sum.wrapping_add(item))
}

#[total]
pub fn sum_of_characters(characters: std::string::Drain<'_>) -> u32 {
    let _len = characters.as_str().as_bytes().len();
    characters.fold(0, |sum, item| sum.wrapping_add(item as u32))
}
