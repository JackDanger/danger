// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A type that lends a `dyn` uniquely. An item is refused exactly if its name has `bad`.

use core::ops::{DerefUnsized, DerefUnsizedMut};
use std::object::{BoxDyn, MutDyn, RefDyn};

#[dyn_form(GuardDyn)]
struct Guard<'a, T>(&'a mut T);

struct GuardDyn<'a, D>(&'a mut BoxDyn<D>);

impl<'a, 'b, D> DerefUnsized<'a> for GuardDyn<'b, D> {
    type Ref = RefDyn<'a, D>;

    fn deref(&'a self) -> RefDyn<'a, D> {
        self.0.as_ref()
    }
}

impl<'a, 'b, D> DerefUnsizedMut<'a> for GuardDyn<'b, D> {
    type Mut = MutDyn<'a, D>;

    fn deref_mut(&'a mut self) -> MutDyn<'a, D> {
        self.0.as_mut()
    }
}

trait Register {
    fn get(&self) -> u8;
    fn slot(&mut self) -> &mut u8;
}

fn writes(guard: &mut Guard<'_, dyn Register>) {
    *guard.slot() = guard.get();
}

fn bad_shared(guard: &Guard<'_, dyn Register>) {
    *guard.slot() = 0;
}

fn bad_overlap(guard: &mut Guard<'_, dyn Register>) {
    let slot = guard.slot();
    *slot = guard.get();
}

fn bad_call(guard: &Guard<'_, dyn FnMut()>) {
    guard();
}

fn bad_call_by_value(guard: &mut Guard<'_, dyn FnOnce()>) {
    (**guard)();
}

struct Reader<'a>(&'a dyn Register);

impl<'a, 'b: 'a> DerefUnsized<'a> for Reader<'b> {
    type Ref = &'a dyn Register;

    fn deref(&'a self) -> &'a dyn Register {
        self.0
    }
}

impl<'a, 'b: 'a> DerefUnsizedMut<'a> for Reader<'b> {
    type Mut = &'a dyn Register;

    fn deref_mut(&'a mut self) -> &'a dyn Register {
        self.0
    }
}

fn bad_kind(reader: &mut Reader<'_>) {
    *reader.slot() = 0;
}
