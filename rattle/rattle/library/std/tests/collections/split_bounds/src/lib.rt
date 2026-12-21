// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A split that returns was at an index that fits.

use std::collections::{LinkedList, VecDeque};

pub fn of_queue(items: &mut VecDeque<u32>, start: usize) -> VecDeque<u32>
    ensures { start ≤ length items.old }
{
    items.split_off(start)
}

pub fn of_list(items: &mut LinkedList<u32>, start: usize) -> LinkedList<u32>
    ensures { start ≤ length items.old }
{
    items.split_off(start)
}

pub fn of_drained(items: &mut Vec<u32>, start: usize)
    ensures { length items.new ≡ start }
{
    items.drain(start..);
}
