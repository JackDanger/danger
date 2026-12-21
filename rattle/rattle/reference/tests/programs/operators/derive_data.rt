// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

fn all<const N: usize>(a: [bool; N]) -> u8 { let mut i = 0; while i < a.len() { if !a[i] { return i as u8 + 1; } i += 1; } 0 }
use core::cmp::Ordering;
#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord)] enum T<X> { Leaf, Node(Box<T<X>>, X, Box<T<X>>), Named { b: i8, a: (u8, bool) } }
#[derive(Clone, Copy, PartialEq, PartialOrd, Default)] struct P { y: i64, pub x: i32 }
fn test() -> u8 { let a = T::Node(Box::new(T::Leaf), 3u8, Box::new(T::Leaf)); let b = T::Node(Box::new(T::Leaf), 4u8, Box::new(T::Leaf));
 { let r_ = all([a == a.clone(), a != b, a < b, a != T::Leaf, T::Leaf < a, b < T::Named { b: -1, a: (1, true) }, T::<u8>::Named { b: -1, a: (9, true) } < T::Named { b: 0, a: (1, true) },
  P { y: 1, x: 9 } < P { y: 2, x: 0 }, P::default() == P { y: 0, x: 0 }]); if r_ != 0 { return r_; } } 0 }
fn main() -> u8 { test() }
