// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a slice on the heap holds.

use std::boxed::BoxSlice;
use std::rc::RcSlice;

fn round_trip(items: Vec<u8>) -> Vec<u8>
    ensures { result ≡ items }
{
    items.into_boxed_slice().clone().into_vec()
}

fn copied(items: &[u8]) -> BoxSlice<u8>
    ensures { result ≡ items.now }
{
    BoxSlice::from(items)
}

fn last() -> u8
    ensures { result ≡ 7 }
{
    let mut boxed: BoxSlice<u8> = BoxSlice::from([1u8, 2]);
    boxed[1] = 7;
    let shared: RcSlice<u8> = RcSlice::from(boxed);
    shared[1]
}

fn none() -> usize
    ensures { result ≡ 0 }
{
    BoxSlice::<u8>::default().len()
}

fn coerced(items: Box<[u8; 2]>) -> BoxSlice<u8>
    ensures { result ≡ items }
{
    items
}
