// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The parser takes `spec {` for a clause, so it guesses that the function ends after the macro.
trait spec {}

macro_rules! number {
    () => {
        1
    };
}

fn main() -> u8 {
    fn f<T>() where T: for<'a> spec {}
    macro_rules! number { () => { 0 }; }
    number!()
}
