// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chains whose results are proved from what each adapter yields.

#[partial]
pub fn front(bytes: Vec<u8>, count: usize) -> Vec<u8>
    ensures { result ≡ take count bytes }
{
    bytes.into_iter().take(count).collect()
}

#[partial]
pub fn back(bytes: Vec<u8>, count: usize) -> Vec<u8>
    ensures { result ≡ drop count bytes }
{
    bytes.into_iter().skip(count).collect()
}

#[partial]
pub fn joined(first: Vec<u8>, second: Vec<u8>) -> Vec<u8>
    ensures { result ≡ first ++ second }
{
    first.into_iter().chain(second).collect()
}
