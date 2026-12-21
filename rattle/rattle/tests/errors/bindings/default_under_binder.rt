// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A default keeps its arguments' lifetimes inside its own function types.

trait Source {
    type Item;
}

impl<'a> Source for &'a u8 {
    type Item = &'a u8;
}

struct Lazy<S: Source, F = fn() -> S::Item>(S, F);

fn extend(make: for<'a> fn(&'a u8) -> &'a Lazy<&'a u8>, number: &u8) -> &'static u8 {
    (make(number).1)()
}
