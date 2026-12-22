// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these has two readings that would run different code, so it is refused.

trait Source {
    type Item;
}

impl<T> Source for Option<T> {
    type Item = u8;
}

fn bound_is_ignored() where Option<bool>: Source {}

trait Takes<T> {
    fn take(&self, value: T);
}

trait TakesBoth: Takes<u8> + Takes<i32> {}

fn through_dyn(both: &dyn TakesBoth) {
    both.take(0);
}
