// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Three functions in C. Their contracts are axioms of each program that uses this crate.

#![total]

unsafe extern "C" {
    #[total]
    pub safe fn quotient(x: u32, y: u32) -> u32
        requires { 0 < y }
        ensures { result ≡ x / y };

    #[total]
    pub safe fn exchange(a: &mut u32, b: &mut u32)
        ensures { (a.new ≡ b.old) × (b.new ≡ a.old) };

    #[total]
    safe fn last(all: &[u32]) -> u32
        requires { 0 < length all.now }
        ensures { result ≡ specs.last all.now };
}

/// Its callers don't see the import, but their verdicts list it.
pub fn second(a: u32, b: u32) -> u32
    ensures { result ≡ b }
{
    last(&[a, b])
}
