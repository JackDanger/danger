// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It uses the global heap, and never aborts for lack of memory.

#![total]

use std::alloc::Global;
use std::collections::{BTreeMap, BTreeSet};

fn add(numbers: &mut Vec<u8>) -> bool
    spec { λ run. limited_to (λ _ _. all_but runs_out_of_heap) this-clauses run }
{
    numbers.try_push(1).is_ok()
}

fn make_room(text: &mut String) -> bool
    spec { λ run. limited_to (λ _ _. all_but runs_out_of_heap) this-clauses run }
{
    text.try_reserve(8).is_ok()
}

fn keep(number: u8) -> bool
    spec { λ run. limited_to (λ _ _. all_but runs_out_of_heap) this-clauses run }
{
    let (mut map, mut set) = (BTreeMap::new(), BTreeSet::new());
    if map.try_put(number, number).is_err() || set.try_put(number).is_err() {
        return false;
    }
    map.get(&number) == Some(&number) && set.contains(&number)
}

fn keep_owned(names: &mut BTreeSet<String>, name: String, boxes: &mut BTreeSet<Box<u8>>, it: Box<u8>) -> bool
    spec { λ run. limited_to (λ _ _ _ _ _. all_but runs_out_of_heap) this-clauses run }
{
    names.try_put(name).is_ok() && names.contains("") && boxes.try_put(it).is_ok()
}

fn answer() -> u8
    spec { λ run. limited_to (λ _. all_but runs_out_of_heap) this-clauses run }
{
    let mut numbers = Vec::new();
    if !add(&mut numbers) || numbers.try_reserve(usize::MAX / 2).is_ok() {
        return 1;
    }
    match Box::try_new_in(42u8, Global) {
        Ok(boxed) => *boxed,
        Err(_) => 2,
    }
}

fn main() -> u8
    spec { λ run. limited_to (λ _. all_but runs_out_of_heap) this-clauses run }
{
    if make_room(&mut String::new()) && keep(4) { answer() } else { 3 }
}
