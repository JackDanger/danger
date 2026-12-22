// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these is a mistake.

fn one(_: &u8) -> impl Copy {
    1u8
}

fn sees_through() -> u8 {
    one(&0)
}

fn outlives_an_argument() {
    let mut number = 1;
    let held = one(&number);
    number = 2;
    let _still = held;
}

fn borrows_a_local(number: u8) -> impl Fn() -> u8 {
    || number
}

fn lasts_too_long(number: &u8) -> impl Copy + 'static {
    number
}

trait Same<A, B> {}

impl<A> Same<A, A> for u8 {}

fn lacks_it_at_these_lifetimes(_: &u8) -> impl Same<&u8, &'static u8> {
    1u8
}

trait Marked {}

fn lacks_its_trait() -> impl Marked {
    1u8
}
