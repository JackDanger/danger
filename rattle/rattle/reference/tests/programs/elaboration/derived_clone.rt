// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 12

#[derive(Copy)]
struct Odd(u8);

impl Clone for Odd {
    fn clone(&self) -> Odd { Odd(self.0 + 1) }
}

#[derive(Clone, Copy)]
struct Plain(Odd);

#[derive(Clone, Copy)]
struct Generic<T>(T);

fn main() -> u8 { 10 * Plain(Odd(1)).clone().0.0 + Generic(Odd(1)).clone().0.0 }
