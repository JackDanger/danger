// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// These are accepted.

fn unused<T: Copy>(_value: T) -> impl Copy + 'static {
    1u8
}

fn implied<'a, 'b, T>(value: &'a &'b T) -> impl Copy + 'a {
    value
}

fn uncaptured<T: Copy>(_value: T, byte: &u8) -> impl Fn() -> u8 + '_ {
    move || *byte
}

fn passed_on<T: Copy>(value: T) -> impl Copy + 'static {
    unused(value)
}

// These aren't.

fn a_parameter<T: Copy>(value: T) -> impl Copy + 'static {
    value
}

fn elided<T: Copy>(value: T, _other: &u8) -> impl Copy + '_ {
    value
}

fn a_lifetime_in_a_bound<'a>(byte: &'a u8) -> impl Fn() -> &'a u8 + 'static {
    move || byte
}

fn a_second_bound<'a, 'b>(byte: &'a u8, _other: &'b u8) -> impl Copy + 'a + 'b {
    byte
}
