// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proof can learn from `Default` and `From`.

#![total]

mod boxed;
mod collections;
mod defaults;
mod environment;
mod paths;

fn empty() -> Vec<u8>
    ensures { result ≡ [] }
{
    Vec::default()
}

fn copied(items: &[u8]) -> Vec<u8>
    ensures { result ≡ items.now }
{
    Vec::from(items)
}

fn listed() -> Vec<u8>
    ensures { result ≡ [ 1, 2 ] }
{
    Vec::from([1u8, 2])
}

fn empty_by_default() -> (Vec<u8>, Vec<u8>)
    ensures { result ≡ ([], []) }
{
    (None.unwrap_or_default(), Err(0u8).unwrap_or_default())
}

fn through_bounds<T: Default, U: From<T>>() -> U
    ensures { (first : T) × T-Default.is_default first × U-From.from_gives first result }
{
    U::from(T::default())
}
