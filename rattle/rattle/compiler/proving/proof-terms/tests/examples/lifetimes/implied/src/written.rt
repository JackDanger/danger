// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A written `T: 'a` asks nothing more of a caller's bounds, unless a `dyn` could keep them for `'a`.

use crate::{Named, elsewhere};

trait Size {
    fn size(&self) -> u8;
}

fn sorted<T: Ord>(all: &mut [T]) {
    all.sort();
}

fn copies<T: Clone + Drop>(all: &[T]) -> Vec<T> {
    all.iter().cloned().collect()
}

trait Source {
    type Item;

    fn size_of(&self, item: &Self::Item) -> u8
    where
        Self::Item: Size;
}

/// The method's own bound holds only for the call, whatever the header says of `T`.
impl<'a, T: 'a> Source for &'a [T] {
    type Item = T;

    fn size_of(&self, item: &T) -> u8
    where
        T: Size,
    {
        item.size()
    }
}

fn size_by<S: Source>(source: &S, item: &S::Item) -> u8
where
    S::Item: Size,
{
    source.size_of(item)
}

fn size_by_slice<T: Size>(all: &[T], item: &T) -> u8 {
    size_by(&all, item)
}

fn erased<'a, T: Size + 'a>(it: &'a T) -> &'a dyn Size {
    it
}

fn erased_again<'a, T: Size + 'a>(it: &'a T) -> &'a dyn Size {
    erased(it)
}

fn shared_elsewhere<'a, T: Size + Sync + 'a>(it: &'a T) -> u8 {
    elsewhere(move || it.size())
}

fn forever<T: Named + 'static>(it: &T) -> u8 {
    *it.name()
}

fn forever_again<T: Named + 'static>(it: &T) -> u8 {
    forever(it)
}
