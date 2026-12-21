// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure's result implies `T: 'a`, though it takes and captures no `T`.

fn viewed<'a, T>(_: &'a u8) -> Option<&'a T> {
    None
}

fn from_an_argument<T>(it: Option<&u8>) -> Option<&T> {
    it.and_then(|byte| viewed(byte))
}

fn from_a_capture<T>(it: &u8) -> Option<&T> {
    None.or_else(|| viewed(it))
}

fn within_the_call<T>(it: u8) -> bool {
    Some(&it).and_then(|byte| viewed::<T>(byte)).is_some()
}

fn from_nothing<T>(it: Option<u8>) -> bool {
    it.and_then(|_| None::<&T>).is_some()
}

fn copied_to<'a, T>(_: &'a u8, _: &T) -> Option<&'a T> {
    None
}

/// This one captures a `T`, but not for as long.
fn beside_a_shorter_capture<'a, T>(arena: &'a u8, it: &T) -> Option<&'a T> {
    None.or_else(|| copied_to(arena, it))
}
