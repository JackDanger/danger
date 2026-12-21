// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what a slice's arrays and a `NonZero` promise.
#![total]

use core::num::NonZero;

pub fn front(bytes: &[u8]) -> [u8; 2]
    requires { 2 ≤ length bytes.now }
    ensures { result ≡ take 2 bytes.now }
{
    *bytes.first_chunk::<2>().unwrap()
}

pub fn pairs(bytes: &[u8]) -> (usize, usize)
    ensures { (result.0 ≡ length bytes.now / 2) × result.1 < 2 }
{
    let (whole, rest) = bytes.as_chunks::<2>();
    (whole.len(), rest.len())
}

pub fn divided(value: u32, by: u32) -> Option<u32>
    ensures { elim result [ Some it ↦ it ≡ value / by | None ↦ by ≡ 0 ] }
{
    let Ok(by) = NonZero::try_from(by) else { return None };
    Some(value / by.get())
}
