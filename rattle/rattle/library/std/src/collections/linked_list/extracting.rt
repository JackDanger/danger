// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Taking some elements out of a `LinkedList`.

use super::LinkedList;
use core::mem;

impl<T: Drop> LinkedList<T> {
    /// What it hasn't tested goes back when it is dropped.
    pub fn extract_if<F: FnMut(&mut T) -> bool + Unconditional>(&mut self, test: F) -> ExtractIf<'_, T, F> {
        let rest = mem::replace(self, LinkedList::new());
        ExtractIf { kept: self, rest, test }
    }
}

pub struct ExtractIf<'a, T, F> {
    kept: &'a mut LinkedList<T>,
    rest: LinkedList<T>,
    test: F,
}

impl<T: Drop, F: FnMut(&mut T) -> bool + Unconditional> Iterator for ExtractIf<'_, T, F> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        while !self.rest.is_empty() {
            let others = self.rest.split_off(1);
            let mut first = mem::replace(&mut self.rest, others);
            if let Some(element) = first.front_mut()
                && (self.test)(element)
            {
                return first.pop_front();
            }
            self.kept.append(&mut first);
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.rest.len()))
    }
}

impl<T: Drop, F: Drop> Drop for ExtractIf<'_, T, F> {
    fn drop(&mut self) {
        self.kept.append(&mut self.rest);
    }
}
