// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Debug;
use std::sync::{Arc, Weak};

fn main() {
    println!("{} {}", size_of::<Option<Weak<u8>>>(), size_of::<Option<std::rc::Weak<u8>>>());

    let empty = Weak::<u8>::new();
    println!("{:?} {} {}", empty.upgrade(), empty.strong_count(), empty.weak_count());

    let mut owner = Arc::new(1u8);
    let weak = Arc::downgrade(&owner);
    println!("{} {} {}", empty.ptr_eq(&empty.clone()), empty.ptr_eq(&weak), weak.weak_count());
    println!("{:?}", Arc::get_mut(&mut owner));

    let objects: [Weak<dyn Debug>; 2] = [empty, weak];
    println!("{:?}", objects.map(|object| object.upgrade()));
    println!("{:?}", Arc::get_mut(&mut owner));
}
