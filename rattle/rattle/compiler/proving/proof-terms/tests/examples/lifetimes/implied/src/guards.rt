// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A drop assumes the `'b: 'a` that its type implies, and whoever holds the value shows it.

struct Guard<'a, 'b>(&'a mut Option<&'b u8>);

impl Guard<'_, '_> {
    fn clear(&mut self) {
        *self.0 = None;
    }

    fn is_set(&self) -> bool {
        self.0.is_some()
    }
}

impl Drop for Guard<'_, '_> {
    fn drop(&mut self) {
        self.clear();
    }
}

#[derive(Drop)]
struct Outer<'a, 'b>(Option<Guard<'a, 'b>>);

fn end_outer(_outer: Outer<'_, '_>) {}

fn in_closures(byte: u8) -> bool {
    let mut slot = Some(&byte);
    let guard = Guard(&mut slot);
    let inner = move || guard.is_set();
    let outer = move || inner();
    let was_set = outer();
    core::mem::drop(outer);
    was_set
}
