// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A boxed `dyn Iterator` is an iterator too.

use core::object::{DynDoubleEndedIterator, DynExactSizeIterator, DynIterator};
use super::BoxDyn;

impl<D: DynIterator> Iterator for BoxDyn<D> {
    type Item = D::Item;

    #[partial]
    fn next(&mut self) -> Option<D::Item> {
        D::next(self.as_mut())
    }

    #[partial]
    fn size_hint(&self) -> (usize, Option<usize>) {
        D::size_hint(self.as_ref())
    }

    #[partial]
    fn nth(&mut self, index: usize) -> Option<D::Item>
    where
        D::Item: Drop,
    {
        Iterator::nth(&mut self.as_mut(), index)
    }
}

impl<T, D: DynIterator<Item = T> + DynDoubleEndedIterator<Item = T>> DoubleEndedIterator for BoxDyn<D> {
    #[partial]
    fn next_back(&mut self) -> Option<T> {
        D::next_back(self.as_mut())
    }

    #[partial]
    fn nth_back(&mut self, index: usize) -> Option<T>
    where
        T: Drop,
    {
        DoubleEndedIterator::nth_back(&mut self.as_mut(), index)
    }
}

impl<T, D: DynIterator<Item = T> + DynExactSizeIterator> ExactSizeIterator for BoxDyn<D> {
    #[partial]
    fn len(&self) -> usize {
        D::len(self.as_ref())
    }
}
