// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `MaybeUninit` is copied, repeated, transmuted and shortened, and has no niche.

#![dialect(Rust)]

use std::cell::Cell;
use std::mem::{MaybeUninit, align_of, size_of, transmute};

fn is_send<T: Send>() {}

fn is_sync<T: Sync + Unpin>() {}

fn main() {
    let first = MaybeUninit::new(7u32);
    let second = first.clone();
    let mut numbers = [MaybeUninit::<u16>::uninit(); 3];
    let mut texts: [MaybeUninit<String>; 2] = [const { MaybeUninit::uninit() }; 2];
    for (index, room) in numbers.iter_mut().enumerate() {
        room.write(index as u16 * 3);
    }
    texts[0].write(String::from("a"));
    texts[1].write(String::from("bc"));
    unsafe {
        let (numbers, texts): ([u16; 3], [String; 2]) = (transmute(numbers), transmute(texts));
        println!("{} {} {numbers:?} {texts:?}", first.assume_init(), second.assume_init());
    }

    let sizes = (size_of::<Option<MaybeUninit<bool>>>(), size_of::<Option<MaybeUninit<&u8>>>());
    println!("{sizes:?} {}", align_of::<MaybeUninit<u64>>());
    println!("{}", std::any::type_name::<MaybeUninit<u8>>());
    is_send::<MaybeUninit<Cell<u8>>>();
    is_sync::<MaybeUninit<u8>>();

    let mut large = MaybeUninit::<[u64; 4096]>::uninit();
    large.write([5; 4096]);
    let long: MaybeUninit<&'static str> = MaybeUninit::new("short");
    let short: MaybeUninit<&str> = long;
    unsafe { println!("{} {}", large.assume_init()[4095], short.assume_init()) };
}
