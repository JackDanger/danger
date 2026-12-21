// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adler-32, as RFC 1950 defines it in 2.2 and 9.

ghost { use Rattle.format.specs.Adler32 as twin };

pub fn adler32(bytes: &[u8]) -> u32
    ensures { result ≡ twin.adler32 bytes.now }
{
    let (mut s1, mut s2) = (1, 0);
    for &byte in bytes {
        s1 = (s1 + byte as u32) % 65521;
        s2 = (s2 + s1) % 65521;
    }
    s2 * 65536 + s1
}
