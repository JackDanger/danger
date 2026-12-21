// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads and offsets of raw pointers, through which boxes and references are then replaced.

#![dialect(Rust)]

use std::mem;
use std::ptr::{self, NonNull};

type Pair = Box<(u8, u8)>;

/// The pointer that it reads is then written through, after the receiver was taken.
fn reads_and_redirects() -> (usize, usize) {
    let (mut first, mut second) = (vec![1], vec![2]);
    let mut receiver = &mut first;
    let pointer = &raw mut receiver;
    let outer = &raw const pointer;
    receiver.push({
        unsafe { outer.read().write(&mut second) };
        3
    });
    (first.len(), second.len())
}

/// What it reads is a second `&mut` to the reference, and safe code writes through that.
fn reads_an_alias() -> (usize, usize) {
    let (mut first, mut second) = (vec![1], vec![2]);
    let mut inner = &mut first;
    let outer = &mut inner;
    let pointer = &raw const outer;
    outer.push({
        let alias = unsafe { pointer.read() };
        *alias = &mut second;
        3
    });
    (first.len(), second.len())
}

fn copies_an_alias() -> (usize, usize) {
    let (mut first, mut second) = (vec![1], vec![2]);
    let mut inner = &mut first;
    let outer = &mut inner;
    let pointer = &raw const outer;
    outer.push({
        let alias: &mut &mut Vec<u8> = unsafe { mem::transmute_copy(&*pointer) };
        *alias = &mut second;
        3
    });
    (first.len(), second.len())
}

/// The write itself goes through a pointer of another type.
fn casts_an_offset() -> (usize, usize) {
    let (mut first, mut second) = (vec![1], vec![2]);
    let mut receiver = &mut first;
    let (pointer, other) = (&raw mut receiver, &raw mut second);
    receiver.push({
        unsafe { *pointer.add(0).cast::<*mut Vec<u8>>() = other };
        3
    });
    (first.len(), second.len())
}

struct Holder<T>(T);

fn reads_its_holder() -> (usize, usize) {
    let (mut first, mut second) = (vec![1], vec![2]);
    let mut inner = &mut first;
    let holder = Holder(&mut inner);
    let pointer = NonNull::from(&holder);
    holder.0.push({
        *unsafe { pointer.read() }.0 = &mut second;
        3
    });
    (first.len(), second.len())
}

fn replaces_the_box(pair: &mut &mut Pair) {
    let same = ptr::from_ref(pair);
    let _first = &mut pair.0;
    *unsafe { ptr::read_unaligned(same) } = Box::new((5, 6));
    pair.1 = 7;
}

fn main() {
    assert!(reads_and_redirects() == (2, 1) && reads_an_alias() == (2, 1));
    assert!(copies_an_alias() == (2, 1) && reads_its_holder() == (2, 1));
    assert!(casts_an_offset() == (2, 1));

    let mut pair = Box::new((1, 2));
    replaces_the_box(&mut &mut pair);
    assert!(*pair == (5, 7));
}
