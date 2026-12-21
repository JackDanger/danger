// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these would check if the lifetime that it writes were ignored.

#[derive(Clone, Copy)]
struct Holder<'a>(&'a u8);

impl<'a> Holder<'a> {
    fn new(held: &'a u8) -> Self {
        Self(held)
    }
}

fn in_constructor(short: &u8) {
    Holder::<'static>(short);
}

fn in_call(short: &u8) {
    Holder::<'static>::new(short);
}

fn in_pattern(short: Holder<'_>) {
    let Holder::<'static>(held) = short;
}

fn in_closure(short: &u8) {
    (|held: &'static u8| *held)(short);
}
