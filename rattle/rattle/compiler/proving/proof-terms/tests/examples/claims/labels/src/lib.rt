// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop's label may be a word that the proof uses for itself.

pub fn drain(mut left: u8) -> u8
    ensures { result ≡ 0 }
{
    'given: while left != 0 {
        left -= 1;
    }
    left
}
