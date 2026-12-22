// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method may lend from `self` for as long as the `dyn` lasts.

pub trait Named {
    fn name(&self) -> &u8;
}

pub struct Borrowed<'a>(&'a mut u8);

impl Named for Borrowed<'_> {
    fn name(&self) -> &u8 {
        &*self.0
    }
}

pub fn name_of<'r, 'a>(it: &'r (dyn Named + 'a)) -> &'r u8 {
    it.name()
}

pub fn of_borrowed<'r>(it: &'r Borrowed<'_>) -> &'r u8 {
    name_of(it)
}

pub fn as_named<'a, T: Named + 'a>(it: &'a T) -> &'a dyn Named {
    it
}

pub fn of_generic<T: Named + Send>(it: &T) -> u8 {
    *name_of(it)
}
