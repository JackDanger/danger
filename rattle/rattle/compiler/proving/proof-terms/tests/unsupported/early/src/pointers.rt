// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function pointer that is refused before any proof is generated.

// Limit: A pointer to a function that has over 16 parameters and a `requires` or an `ensures`.
// Error: a pointer to a function of over 16 parameters
pub mod long_signature {
    fn long(
        _: u8, _: u8, _: u8, _: u8, _: u8, _: u8, _: u8, _: u8, _: u8,
        _: u8, _: u8, _: u8, _: u8, _: u8, _: u8, _: u8, _: u8,
    )
        ensures { ⊤ }
    {}

    pub fn case() {
        let _long: fn(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) = long;
    }
}
