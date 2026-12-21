// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's name has a type of its own. The status is the first check that fails, or 0.

#![dialect(Rust)]

fn one() -> u8 {
    1
}

fn two() -> u8 {
    2
}

fn width<T>() -> usize {
    core::mem::size_of::<T>()
}

fn width_of<T>(_value: &T) -> usize {
    width::<T>()
}

fn by_bound<F: Fn() -> u8>(call: F) -> u8 {
    call()
}

fn by_pointer(call: fn() -> u8) -> u8 {
    call()
}

trait Pointer {
    fn is_pointer(&self) -> bool {
        true
    }
}

trait Other {
    fn is_pointer(&self) -> bool {
        false
    }
}

impl Pointer for fn() -> u8 {}
impl<T> Other for &T {}

fn is_called_in_three_ways() -> bool {
    let name = two;
    name() == 2 && by_bound(name) == 2 && by_pointer(name) == 2
}

fn two_names_make_a_pointer(is_first: bool) -> bool {
    let same = if is_first { one } else { one };
    let either = if is_first { one } else { two };
    width_of(&same) == 0 && width_of(&either) == 8 && either() == 2
}

fn instances_stay_apart() -> bool {
    let (narrow, wide) = (width::<u8>, width::<u32>);
    narrow() == 1 && wide() == 4
}

fn main() -> u8 {
    let results = [
        width_of(&one) == 0,
        !(&one).is_pointer(),
        (&(one as fn() -> u8)).is_pointer(),
        is_called_in_three_ways(),
        two_names_make_a_pointer(false),
        instances_stay_apart(),
    ];
    for index in 0..results.len() {
        if !results[index] {
            return index as u8 + 1;
        }
    }
    0
}
