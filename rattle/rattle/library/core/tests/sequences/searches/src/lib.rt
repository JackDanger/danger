// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A search or a count over a slice of any length has an exact result.

#![total]
#![never_panics]

pub fn place(wanted: u8, bytes: &[u8]) -> Option<usize>
    ensures { result ≡ specs.place_from 0 bytes.now (eqb wanted) }
{
    bytes.iter().position(move |it| -> bool ensures { result ≡ eqb wanted it.now } { wanted == *it })
}

pub fn are_small(bytes: &[u8]) -> bool
    ensures { result ≡ specs.all (λ it. ltb it 10) bytes.now }
{
    bytes.iter().all(|it| -> bool ensures { result ≡ ltb it.now 10 } { *it < 10 })
}

pub fn has_zero(bytes: &[u8]) -> bool
    ensures { result ≡ specs.any (eqb 0) bytes.now }
{
    bytes.iter().any(|it| -> bool ensures { result ≡ eqb 0 it.now } { 0 == *it })
}

pub fn counted(bytes: &[u8]) -> usize
    ensures { result ≡ length bytes.now }
{
    bytes.iter().count()
}

pub fn below(limit: u8, bytes: &[u8]) -> usize
    requires { specs.IsPartitioned (λ it. ltb it limit) bytes.now }
    ensures { specs.SplitsAt (λ it. ltb it limit) bytes.now result }
{
    bytes.partition_point(move |it| -> bool ensures { result ≡ ltb it.now limit } { *it < limit })
}
