// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cell::{Cell, OnceCell, RefCell};
use std::cmp::{Ordering, Reverse};
use std::collections::HashSet;
use std::fmt::Display;
use std::hash::Hash;
use std::marker::PhantomData;
use std::sync::Arc;

// ---- A look-up finds `Ordered` or `Shown` only if the library has the impl that it needs.

trait Ordered: Drop {
    fn is_ordered(self) -> bool {
        true
    }
}

impl<T: Ord> Ordered for Probe<T> {}

trait Shown: Drop {
    fn is_shown(self) -> bool {
        true
    }
}

impl<T: Display> Shown for Probe<T> {}

trait Otherwise {
    fn is_ordered(&self) -> bool {
        false
    }

    fn is_shown(&self) -> bool {
        false
    }
}

impl<T> Otherwise for Probe<T> {}

struct Probe<T>(T);

fn look_ups() {
    let (mut number, cell) = (1u8, RefCell::new(1u8));
    println!("{}", Probe(&mut number).is_ordered());
    println!("{} {}", Probe(Arc::new(1u8)).is_ordered(), Probe(Arc::new(1f32)).is_ordered());
    println!("{} {}", Probe(()).is_ordered(), Probe((1u8,)).is_ordered());
    println!("{} {}", Probe(Arc::new(1u8)).is_shown(), Probe(Arc::new(())).is_shown());
    println!("{} {}", Probe(cell.borrow()).is_shown(), Probe(&cell).is_shown());
}

fn compare<T: Ord>(left: T, right: T) {
    println!("{} {} {:?}", left == right, left < right, left.cmp(&right));
}

fn compare_wrapped<T: Ord + Copy>(mut left: T, mut right: T) {
    compare(&mut left, &mut right);
    compare(Arc::new(left), Arc::new(right));
}

#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Tagged(u8, PhantomData<f32>);

fn comparisons() {
    let (mut one, mut two) = (1u8, 2u8);
    println!("{}", Some(&mut one) == Some(&mut two));

    compare((), ());
    compare((2u8,), (1u8,));
    compare((1, 2, 3, 4, 5), (1, 2, 3, 4, 6));
    compare((1, 2, 3, 4, 5, 'a'), (1, 2, 3, 4, 5, 'a'));
    compare(Tagged::default(), Tagged(0, PhantomData));

    compare_wrapped("b", "a");
    compare_wrapped(1, 1);

    let nan = Arc::new(f64::NAN);
    println!("{}", nan == nan.clone());
}

fn count<T: Eq + Hash>(first: T, again: T, other: T) {
    let mut set = HashSet::new();
    println!("{} {} {}", set.insert(first), set.insert(again), set.insert(other));
}

fn hashes() {
    count((-1i8, -1i16, -1i32, -1i64), (-1, -1, -1, -1), (-1, -1, -1, 1));
    count('a', 'a', 'b');
    count(&mut 1u8, &mut 1u8, &mut 2u8);
    count(Box::new(1u8), Box::new(1u8), Box::new(2u8));
    count(Arc::new("a"), Arc::new("a"), Arc::new("b"));
    count(Ok(1u8), Ok(1u8), Err(1u8));
    count(Ordering::Less, Ordering::Less, Ordering::Equal);
    count(Reverse(1u8), Reverse(1u8), Reverse(2u8));
    count((1u8,), (1u8,), (2u8,));
    count((1, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 7));
}

fn conversions() {
    let defaults: (u8, Box<bool>, Arc<String>, Cell<i8>, RefCell<(char,)>, Reverse<u8>) = Default::default();
    println!("{:?}", defaults.clone());

    let boxed: Box<u8> = 1u8.into();
    let shared: Arc<u8> = boxed.into();
    let cell: Cell<u8> = 2u8.into();
    let checked: RefCell<u8> = 3u8.into();
    println!("{shared:>3} {:?} {cell:?} {checked:?}", Arc::<u8>::from(4u8));

    let mut some: Option<u8> = 5u8.into();
    let unique: Option<&mut u8> = (&mut some).into();
    *unique.unwrap() += 1;
    let lent: Option<&u8> = (&some).into();
    println!("{lent:?}");
}

fn cells() {
    let cell = RefCell::new(vec![1]);
    let copy = cell.clone();
    let mut writer = cell.borrow_mut();
    writer.push(2);
    println!("{cell:?} {writer:?} {copy:#?}");
    println!("{0} {0:?}", cell.try_borrow().unwrap_err());
    drop(writer);

    let full: OnceCell<String> = String::from("full").into();
    println!("{:?} {:#?}", full.clone(), OnceCell::<u8>::new().clone());

    let reader = cell.borrow();
    println!("{cell:?} {reader:?} {0} {0:?}", cell.try_borrow_mut().unwrap_err());

    // This panics.
    cell.borrow_mut().push(3);
    println!("{reader:?}");
}

trait Convertible: Drop {
    fn touch(self) {}
}

impl<X: From<f32>> Convertible for X {}

/// The box's `From` makes the number an `f32`.
fn inference() {
    let number = 0.1;
    Box::new(number).touch();
    println!("{}", number + 0.2);
}

fn main() {
    look_ups();
    inference();
    comparisons();
    hashes();
    conversions();
    cells();
}
