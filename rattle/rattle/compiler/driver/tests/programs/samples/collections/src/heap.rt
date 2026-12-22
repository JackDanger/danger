// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::list::List;
use crate::sort::Order;

/// Gives its least item first.
#[derive(Drop)]
pub struct Heap<T> {
    items: List<T>,
}

impl<T: Order> Heap<T> {
    pub fn new() -> Heap<T> {
        Heap { items: List::new() }
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn push(&mut self, item: T) {
        let mut index = self.items.len();
        self.items.push(item);
        while index > 0 {
            let parent = (index - 1) / 2;
            if !self.items.at(index).is_before(self.items.at(parent)) {
                return;
            }
            self.items.swap(index, parent);
            index = parent;
        }
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.items.is_empty() {
            return None;
        }
        let last = self.items.len() - 1;
        self.items.swap(0, last);
        let least = self.items.pop();

        let mut index = 0;
        loop {
            let left = 2 * index + 1;
            if left >= last {
                return least;
            }
            let mut child = left;
            if left + 1 < last && self.items.at(left + 1).is_before(self.items.at(left)) {
                child = left + 1;
            }
            if !self.items.at(child).is_before(self.items.at(index)) {
                return least;
            }
            self.items.swap(index, child);
            index = child;
        }
    }
}
