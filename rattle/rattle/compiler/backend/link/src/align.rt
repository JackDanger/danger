// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Padding up to a multiple of a power of two.

ghost { use Rattle.link.specs.Internal.Sections as spec };
ghost { from Rattle.link.specs.Link use IsAlignment };

/// How far it is to the next multiple of `align`.
#[inline]
pub fn padding_at(address: u64, align: u64) -> u64
    requires { IsAlignment align }
    ensures value { result ≡ spec.padding_at address align }
    ensures is_small { (result < align) × (align ≤ 2 ^ 63) }
{
    remainder(align - remainder(address, align), align)
}

#[inline]
fn remainder(number: u64, align: u64) -> u64
    requires { IsAlignment align }
    ensures value { result ≡ number % align }
    ensures is_small { (result < align) × (align ≤ 2 ^ 63) }
{
    number & (align - 1)
}
