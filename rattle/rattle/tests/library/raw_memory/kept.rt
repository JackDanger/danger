// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `ManuallyDrop` is `Copy` if its value is, so a closure can take just such a field.

#![dialect(Rust)]

use std::mem::ManuallyDrop;

struct Loud {
    kept: ManuallyDrop<u8>,
}

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped");
    }
}

#[derive(Clone, Copy)]
struct Holder(ManuallyDrop<u8>);

fn twice<T: Copy>(kept: ManuallyDrop<T>) -> (T, T) {
    (ManuallyDrop::into_inner(kept), ManuallyDrop::into_inner(kept))
}

fn main() {
    let loud = Loud { kept: ManuallyDrop::new(1) };
    let read = move || {
        let kept = &loud.kept;
        **kept
    };
    println!("{}", read());
    drop(read);

    let holder = Holder(ManuallyDrop::new(3));
    let (copy, all) = (holder, [holder.0; 3]);
    println!("{:?} {} {}", twice(holder.0), *copy.0, *all[2]);
}
