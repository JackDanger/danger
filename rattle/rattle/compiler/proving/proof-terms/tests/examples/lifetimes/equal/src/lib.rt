// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lifetimes that outlive each other, where the header is invariant in one of them.

pub struct Holder<'a>(&'a u8);

fn keep(_: &'static u8) {}

pub fn behind_static<'a>(holder: &'static mut Holder<'a>) {
    let again = &mut *holder;
    keep(again.0);
}

pub fn mutual<'a: 'b, 'b: 'a>(holder: &mut Holder<'b>, byte: &'a u8) -> &'a u8 {
    let again = &mut *holder;
    again.0 = byte;
    again.0
}

pub struct Kept<'a: 'static>(&'a u8);

impl<'a: 'static> Drop for Kept<'a> {
    fn drop(&mut self) {
        keep(self.0);
    }
}
