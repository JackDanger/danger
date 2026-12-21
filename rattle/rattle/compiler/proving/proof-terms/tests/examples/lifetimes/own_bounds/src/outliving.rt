// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound on a generic method's own parameter has a lifetime of its own, if that parameter outlives another.

/// `Iterator` has generic methods with bounds on its `Self`, and those get none.
trait Keeps {
    fn keep<'a, I: Iterator + 'a>(items: &I, kept: &'a u8) -> &'a u8;
}

impl Keeps for u8 {
    fn keep<'a, I: Iterator + 'a>(_: &I, kept: &'a u8) -> &'a u8 {
        kept
    }
}

trait Takes<T> {
    fn take(&self, it: &T);
}

trait Returns {
    fn again<T, V: Takes<T>>(it: &V) -> &V;
}

/// The bound ends with `T`, which `V` may outlive.
fn beside_another_type<'a, R: Returns, T, V: Takes<T>>(it: &'a V, _: &'a T) -> &'a V {
    R::again(it)
}

trait Largest {
    fn largest<T: Ord + 'static>(all: &[T]);
}

/// None of its bounds ends with the call.
impl Largest for u8 {
    fn largest<T: Ord + 'static>(all: &[T]) {
        all.iter().max();
    }
}
