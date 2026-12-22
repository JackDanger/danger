// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nor can filling a vector through a trait, or a call that its contract allows.

use std::collections::HashMap;
use std::ops::{Index, IndexMut};
use std::rc::Rc;
use std::sync::Arc;

pub fn extended(items: &mut Vec<u8>, more: &[u8]) {
    Extend::extend(items, more);
    Extend::extend(items, 0..4);
}

pub fn collected() -> (Vec<u8>, Box<[u8]>, Rc<[u8]>, Arc<[u8]>) {
    (
        Vec::from_iter(0..4),
        Box::<[u8]>::from_iter(0..4),
        Rc::<[u8]>::from_iter(0..4),
        Arc::<[u8]>::from_iter(0..4),
    )
}

pub fn first_zero(items: &mut Vec<u8>) -> Option<u8> {
    items.extract_if(.., |it| *it == 0).next()
}

#[total]
pub fn clear_first(items: &mut Vec<u8>) -> u8
    requires { 0 < length items.old }
{
    let first = *Index::index(&*items, 0);
    *IndexMut::index_mut(items, 0) = 0;
    first
}

#[total]
pub fn doubled(pairs: Vec<[u8; 2]>, items: &Vec<u8>) -> [Vec<u8>; 2] {
    [pairs.into_flattened(), items.repeat(2)]
}

#[total]
pub fn both<'a>(map: &'a mut HashMap<u8, u8>, one: &u8, other: &u8) -> [Option<&'a mut u8>; 2]
    requires { ¬ (one.now ≡ other.now) }
{
    map.get_disjoint_mut([one, other])
}
