// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Transparent structs inside one that goes to C by value.

use std::marker::PhantomData;
use std::mem::MaybeUninit;

#[repr(transparent)]
#[derive(Clone, Copy)]
struct Handle(i32);

#[repr(transparent)]
#[derive(Drop)]
struct Tagged<T: Drop>(T, PhantomData<String>);

#[repr(C)]
#[derive(Drop)]
struct Entry {
    weight: Tagged<f32>,
    share: MaybeUninit<f32>,
    handle: Handle,
    spare: MaybeUninit<u32>,
}

unsafe extern "C" {
    safe fn filled(it: Entry) -> Entry;
}

fn main() {
    let entry = filled(Entry {
        weight: Tagged(1.5, PhantomData),
        share: MaybeUninit::uninit(),
        handle: Handle(4),
        spare: MaybeUninit::uninit(),
    });
    assert!(entry.weight.0 == 3.0 && entry.handle.0 == 5);
    unsafe { assert!(entry.share.assume_init() == 1.5 && entry.spare.assume_init() == 7) };
}
