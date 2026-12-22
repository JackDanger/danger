// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Inserts, removes and splits at each index, with room to spare and without.

use std::fmt::Debug;

fn make<T>(len: usize, spare: usize, element: &impl Fn(usize) -> T) -> Vec<T> {
    let mut elements = Vec::with_capacity(len + spare);
    for index in 0..len {
        elements.push(element(index));
    }
    elements
}

fn shift<T: Debug>(element: impl Fn(usize) -> T) {
    for (len, spare) in [(0, 0), (3, 0), (3, 2)] {
        for index in 0..=len {
            let mut elements = make(len, spare, &element);
            elements.insert(index, element(9));
            print!("{elements:?} ");

            let removed = elements.remove(len - index);
            let mut rest = elements.split_off(index);
            print!("{removed:?} {elements:?} {rest:?} ");

            rest.append(&mut elements);
            println!("{elements:?} {rest:?}");
        }
    }
}

fn main() {
    shift(|number| number as u8);
    shift(|number| number.to_string());
    shift(|_| ());
}
