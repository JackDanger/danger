// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `pin!` takes its value, and what it gives can't outlive the temporary.

use std::pin::pin;

#[derive(Drop)]
struct Fixed(Box<u8>);

fn keep<T>(_: &pin mut T) {}

fn uses_after(fixed: Fixed) -> Fixed {
    keep(pin!(fixed));
    fixed
}

fn returns<'a>(fixed: Fixed) -> &'a pin mut Fixed {
    pin!(fixed)
}

fn main() {}
