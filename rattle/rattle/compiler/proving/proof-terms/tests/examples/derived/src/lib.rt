// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Derived drops and clones, which ask nothing of their author.

#[derive(Drop)]
#[total]
pub struct Pair<T> {
    left: T,
    right: Option<T>,
    count: u8,
}

#[derive(Drop)]
pub enum Tree<T> {
    Leaf,
    Node(T, Box<Tree<T>>, Box<Tree<T>>),
}

#[derive(Drop)]
#[total]
pub struct Lent<'a, T> {
    place: &'a mut T,
    old: T,
}

#[derive(Clone, Copy)]
#[total]
pub struct Point {
    x: u8,
    y: u8,
}

#[derive(Clone, Drop)]
#[total]
pub enum Shape<T> {
    Empty,
    Dot(Point),
    Labeled { at: Point, label: T },
}

/// A clone has the invariant, since the original does.
#[derive(Clone, Drop)]
pub struct Bounded {
    value: u8,
    limit: u8,
    ghost fits: { value ≤ limit },
}

#[derive(Clone, Drop)]
pub enum Gauge {
    Off,
    On { level: u8, limit: u8, ghost fits: { level ≤ limit } },
}

/// The fields that the invariant doesn't name may have any clone.
#[derive(Clone, Drop)]
pub struct Stack<const N: usize, T> {
    item: [T; N],
    pub label: T,
    pub item_count: usize,
    ghost fits: { item_count ≤ N },
}

#[derive(Clone, Drop)]
pub enum Reading<T> {
    Exact { level: u8, limit: T, ghost is_small: { level < 10 } },
    Rough { level: T, limit: u8, ghost is_small: { limit < 10 } },
}

pub fn drop_early(bounded: Bounded) {
    drop(bounded);
}

/// Its drop uses `T`'s, though `'a` may have ended.
#[derive(Drop)]
pub struct Beside<'a, T: 'a> {
    pub lent: &'a T,
    pub owned: T,
}

pub fn drop_beside<'a, T: Drop>(lent: &'a T, owned: T) {
    let _both = Beside { lent, owned };
}

pub struct Shorter<'b, T: 'b>(pub &'b u8, pub T);

impl<'b, T: Drop + 'b> Drop for Shorter<'b, T> {
    fn drop(&mut self) {}
}

/// Its drop still has `T: 'b`.
#[derive(Drop)]
pub struct Longer<'a: 'b, 'b, T: 'a>(pub &'a u8, pub Shorter<'b, T>);
