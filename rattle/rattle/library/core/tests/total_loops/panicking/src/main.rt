// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that end, over an iterator whose `next` may panic.
#![total]

#[derive(Drop)]
struct Countdown(u8);

impl Iterator for Countdown {
    type Item = u8;

    fn next(&mut self) -> Option<u8>
        panics_only_if { ⊤ }
    {
        self.0 = self.0.checked_sub(1).unwrap();
        Some(self.0)
    }
}

fn second_argument() -> Option<String>
    panics_only_if { ⊤ }
{
    std::env::args().nth(2)
}

fn is_right() -> bool
    panics_only_if { ⊤ }
{
    matches!(Countdown(9).take(1).next(), Some(8))
        && matches!(Countdown(9).nth(2), Some(6))
        && matches!(Countdown(9).skip(1).next(), Some(7))
        && second_argument().is_none()
}

#[partial]
fn main() -> u8 {
    if is_right() { 0 } else { 1 }
}
