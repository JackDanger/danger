// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A name inside another has to meet a bound, at that bound's arguments.

trait Tag<X> {}

impl Tag<u16> for u8 {}

impl Tag<u8> for u8 as Narrow {}

trait Get {
    fn get() {}
}

impl<T: Tag<u16>> Get for T as Via {}

fn unused() {
    Via::<Narrow>::get()
}
