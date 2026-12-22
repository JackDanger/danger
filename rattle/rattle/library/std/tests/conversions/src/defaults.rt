// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `default` gives.

use core::cmp::Reverse;
use core::mem;
use core::num::Wrapping;
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::rc::Rc;

fn scalars() -> (u32, i8, bool, char)
    ensures { result ≡ (0, pos 0, false, 0) }
{
    Default::default()
}

fn wrapped() -> (Option<u8>, u8, u16, Box<u8>, Rc<u8>)
    ensures { result ≡ (None, 0, 0, 0, 0) }
{
    (Option::default(), Reverse::<u8>::default().0, Wrapping::<u16>::default().0, Box::default(), Rc::default())
}

fn second() -> u8
    ensures { result ≡ 0 }
{
    let pair: [u8; 2] = Default::default();
    pair[1]
}

fn moved(items: &mut Vec<u8>) -> Vec<u8>
    ensures { (result ≡ items.old) × (items.new ≡ []) }
{
    mem::take(items)
}

fn sizes() -> (usize, usize, usize)
    ensures { result ≡ (0, 0, 0) }
{
    (HashSet::<u8>::default().len(), BTreeMap::<u8, u8>::default().len(), VecDeque::<u8>::default().len())
}
