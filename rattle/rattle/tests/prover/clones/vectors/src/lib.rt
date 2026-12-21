// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector's clone is equal if its elements' clones are, and is always as long.

pub fn copy(names: &Vec<String>) -> Vec<String>
    ensures { result ≡ names.now }
{
    names.clone()
}

pub fn copy_rows(rows: &Vec<Vec<u8>>) -> Vec<Vec<u8>>
    ensures { result ≡ rows.now }
{
    rows.clone()
}

pub fn copy_any<T: Clone>(items: &Vec<T>) -> Vec<T>
    ensures { length result ≡ length items.now }
{
    items.clone()
}

pub fn append(bytes: &mut Vec<u8>, more: &[u8])
    ensures { bytes.new ≡ bytes.old ++ more.now }
{
    bytes.extend_from_slice(more)
}

pub fn sevens(count: usize) -> Vec<u8>
    ensures { result ≡ specs.replicate count 7 }
{
    vec![7; count]
}
