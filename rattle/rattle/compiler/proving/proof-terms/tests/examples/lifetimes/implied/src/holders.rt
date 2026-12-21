// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct's `&'a T` implies `T: 'a` for its methods and its impls, and their callers show that.

use core::marker::Unconditional;
use crate::Named;

struct View<'a, T> {
    next: Option<&'a T>,
}

impl<T> Drop for View<'_, T> {
    fn drop(&mut self) {}
}

impl<'a, T: Named> View<'a, T> {
    fn new() -> Self {
        View { next: None }
    }

    fn set(&mut self, it: &'a T) {
        self.next = Some(it);
    }

    fn take(&mut self) -> Option<&'a T> {
        self.next.take()
    }
}

impl<'a, T: Named> Iterator for View<'a, T> {
    type Item = &'a u8;

    fn next(&mut self) -> Option<&'a u8> {
        Some(View::take(self)?.name())
    }
}

/// No loan reaches the lifetime that `new` is called at.
fn view_of<'a, T: Named>(it: &'a T) -> View<'a, T> {
    let mut view = View::new();
    view.set(it);
    view
}

fn names<T: Named>(it: &T) -> Vec<&u8> {
    view_of(it).collect()
}

fn of_a_local<T: Named + Drop>(it: T) -> bool {
    let is_empty = names(&it).is_empty();
    is_empty
}

fn use_up<A, F: FnOnce(A) + Unconditional>(it: A, work: F) {
    work(it)
}

/// The closure drops its argument, so it needs the `dyn`'s lifetime to outlive the view's.
fn dropped_by_a_closure(view: View<'_, &dyn Named>) {
    use_up(view, |_view| {})
}
