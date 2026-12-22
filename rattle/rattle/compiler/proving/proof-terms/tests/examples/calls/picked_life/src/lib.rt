// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic method's own bound has a lifetime that its caller picks, which is none of the impl's.

pub trait Choose<'a> {
    fn choose<'c, T: Clone>(&'c self, it: &'c T) -> &'c T {
        it
    }
}

pub struct Both<'a, 'b>(&'a u8, &'b u8);

impl<'a, 'b> Choose<'a> for Both<'a, 'b> {}

fn chosen<'a, C: Choose<'a>>(chooser: &C) -> u8 {
    *chooser.choose(&1u8)
}

pub fn of_both(both: &Both<'_, '_>) -> u8 {
    chosen(both)
}
