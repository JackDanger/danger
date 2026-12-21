// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A heap that a function is given has a vector's facts.

ghost { from Rattle.alloc.specs.Vec use All };

use std::collections::BinaryHeap;

pub fn length_fits<T: Ord>(heap: &BinaryHeap<T>, size: usize)
    ensures { length heap.now < 2 ^ usize_bits }
{}

pub fn are_bytes(heap: &mut BinaryHeap<u8>)
    ensures { All {0} heap.new (λ it. it < 256) }
{}
