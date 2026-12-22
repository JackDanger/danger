// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values that are dropped after what they borrow, which their drops don't read.

#![dialect(Rust)]

use std::cell::{Cell, OnceCell, RefCell};
use std::mem::ManuallyDrop;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

#[derive(Debug)]
enum Part<'a> {
    Number(Box<i32>),
    Pointer(Rc<RefCell<Option<&'a i32>>>),
}

fn one_element_points_to_another() {
    let parts = vec![Part::Number(Box::new(0)), Part::Pointer(Rc::new(RefCell::new(None)))];
    if let (Part::Number(number), Part::Pointer(pointer)) = (&parts[0], &parts[1]) {
        *pointer.borrow_mut() = Some(&*number);
    };
}

fn owners() {
    let (_arc, _cell, _once, _mutex, _kept);
    let number = 1;
    _arc = Arc::new(&number);
    _cell = Cell::new(&number);
    _once = OnceCell::new();
    _once.get_or_init(|| &number);
    _mutex = Mutex::new(&number);
    _kept = ManuallyDrop::new(&number);
}

fn parts_of_a_slice() {
    let (_split, _at_most, _inclusive, _runs);
    let (numbers, zero) = ([1, 0, 2], 0);
    _split = numbers.split(|n| *n == zero);
    _at_most = numbers.splitn(2, |n| *n == zero);
    _inclusive = numbers.split_inclusive(|n| *n == zero);
    _runs = numbers.chunk_by(|a, b| a == b);
}

fn mutable_parts_of_a_slice() {
    let (_split, _at_most, _inclusive, _runs);
    let (mut a, mut b, mut c, mut d) = ([1, 0], [1, 0], [1, 0], [1, 0]);
    _split = a.split_mut(|n| *n == 0);
    _at_most = b.splitn_mut(2, |n| *n == 0);
    _inclusive = c.split_inclusive_mut(|n| *n == 0);
    _runs = d.chunk_by_mut(|x, y| x == y);
}

fn trait_object() {
    let _object: Option<&mut dyn Iterator<Item = u8>>;
    let mut numbers = 0..3;
    _object = Some(&mut numbers);
}

fn main() {
    one_element_points_to_another();
    owners();
    parts_of_a_slice();
    mutable_parts_of_a_slice();
    trait_object();
}
