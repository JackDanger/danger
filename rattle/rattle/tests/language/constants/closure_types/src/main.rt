// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value whose type names a closure has that closure's generic parameters, so no static holds it.

#![dialect(Rust)]

use std::marker::PhantomData;

const BYTES: [u8; 2] = [1, 2];

fn has_hook<T: 'static>(value: T, is_on: bool) -> bool {
    let hook = Some(move || drop(value));
    let chosen = if is_on { &hook } else { &None };
    chosen.is_some()
}

const fn measure<F>() -> (usize, PhantomData<F>) {
    (size_of::<F>(), PhantomData)
}

fn point_to<F>(closure: &F, measured: &(usize, PhantomData<F>)) -> *const F {
    assert!(measured.0 == size_of::<F>());
    closure
}

fn with_const_block<T: 'static>(value: T) {
    point_to(&move || drop(value), &const { measure() });
}

fn beside_a_lasting_borrow() -> u8 {
    let bytes: &'static [u8; 2] = &BYTES;
    let one = &const { || 1 };
    one() & bytes[0]
}

fn is_set<F>(_closure: F, slot: &'static Option<F>) -> bool {
    slot.is_some()
}

fn main() {
    assert!(!has_hook(true, false) && has_hook(true, true));
    with_const_block([1u64; 4]);
    assert!(beside_a_lasting_borrow() == 1);
    assert!(!is_set(|| 1, &None));
}
