// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proof can learn from the functions that move values into, out of and through a place.

#![never_panics]

use std::mem::{self, ManuallyDrop};

fn take(bytes: &mut Vec<u8>) -> Vec<u8>
    ensures { result ≡ bytes.old }
{
    mem::take(bytes)
}

fn insert(item: &mut Option<u8>)
    ensures { item.new ≡ Some 1 }
{
    *item.insert(3) /= 2;
}

fn get_or_insert(item: &mut Option<u8>)
    ensures { item.new ≡ elim item.old [ Some n ↦ Some (n / 2) | None ↦ Some 3 ] }
{
    *item.get_or_insert(7) /= 2;
}

fn get_or_insert_default(item: &mut Option<u8>)
    ensures { item.new ≡ Some 7 }
{
    *item.get_or_insert_default() = 7;
}

fn get_or_insert_drops<'a>(item: &mut Option<&'a mut u8>, unused: &'a mut u8)
    requires { item.old ≢ None }
    ensures { unused.new ≡ unused.old }
{
    item.get_or_insert(unused);
}

fn zip(one: u8, other: Option<bool>) -> Option<(u8, bool)>
    ensures { result ≡ elim other [ Some flag ↦ Some (one, flag) | None ↦ None ] }
{
    Some(one).zip(other)
}

fn unzip(one: u8, other: bool) -> (Option<u8>, Option<bool>)
    ensures { result ≡ (Some one, Some other) }
{
    Some((one, other)).unzip()
}

fn xor(item: Option<u8>) -> Option<u8>
    ensures { result ≡ elim item [ Some _ ↦ None | None ↦ Some 7 ] }
{
    item.xor(Some(7))
}

fn transpose_twice(item: Option<Result<u8, bool>>) -> Option<Result<u8, bool>>
    ensures { result ≡ item }
{
    item.transpose().transpose()
}

fn result_as_mut(item: &mut Result<u8, u8>)
    ensures { item.new ≡ elim item.old [ Ok n ↦ Ok (n / 2) | Err n ↦ Err n ] }
{
    if let Ok(n) = item.as_mut() {
        *n /= 2;
    }
}

fn result_copied(item: &Result<u8, u8>) -> Result<u8, &u8>
    ensures { item.now ≡ elim result [ Ok n ↦ Ok n | Err n ↦ Err n.now ] }
{
    item.as_ref().copied()
}

fn as_deref(bytes: &Option<Vec<u8>>) -> usize
    ensures { result ≡ elim bytes.now [ Some all ↦ length all | None ↦ 0 ] }
{
    match bytes.as_deref() {
        Some(all) => all.len(),
        None => 0,
    }
}

fn as_deref_mut(item: &mut Result<Box<u8>, bool>)
    ensures { item.new ≡ elim item.old [ Ok n ↦ Ok (n / 2) | Err flag ↦ Err flag ] }
{
    if let Ok(n) = item.as_deref_mut() {
        *n /= 2;
    }
}

fn as_deref_mut_reborrows(mut item: Option<&mut u8>)
    ensures { elim item [ Some n ↦ n.new ≡ 7 | None ↦ ⊤ ] }
{
    if let Some(n) = item.as_deref_mut() {
        *n = 7;
    }
}

fn as_mut_slice(items: &mut [u8; 2]) -> usize
    ensures { (result ≡ length items.old) × (items.new ≡ items.old) }
{
    items.as_mut_slice().len()
}

fn manually_drop(n: u8) -> u8
    ensures { result ≡ n / 2 }
{
    let mut slot = ManuallyDrop::new(n);
    *slot /= 2;
    ManuallyDrop::into_inner(slot)
}

fn clone_manually_drop(bytes: &ManuallyDrop<Vec<u8>>) -> ManuallyDrop<Vec<u8>>
    ensures { result.value ≡ bytes.now.value }
{
    bytes.clone()
}

fn clone_from(target: &mut u8, source: &u8)
    ensures { target.new ≡ source.now }
{
    target.clone_from(source);
}

pub fn sets_through_a_flat_view() -> u8
    ensures { result ≡ 9 }
{
    let mut grid = [[1, 2], [3, 4]];
    let rows: &mut [[u8; 2]] = &mut grid;
    rows.as_flattened_mut()[3] = 9;
    grid[1][1]
}

pub fn last_of_pairs(pairs: &[[u8; 2]]) -> u8
    requires { length pairs.now ≡ 3 }
{
    pairs.as_flattened()[5]
}
