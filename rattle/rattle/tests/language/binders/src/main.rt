// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds under a `for<..>` that leave an associated type open.

#![dialect(Rust)]

mod linear;
mod two_calls;

use std::cell::Cell;
use std::fmt::Display;

fn count<T>(list: &T) -> usize
where
    for<'a> &'a T: IntoIterator,
{
    let mut count = 0;
    for _ in list {
        count += 1;
    }
    count
}

fn sum<T>(list: &T) -> u32
where
    for<'a> &'a T: IntoIterator<Item = &'a u32>,
{
    list.into_iter().sum()
}

fn bump<T>(list: &mut T)
where
    for<'a> &'a mut T: IntoIterator<Item = &'a mut u32>,
{
    for it in &mut *list {
        *it += 1;
    }
    for it in list {
        *it *= 2;
    }
}

// A bound can name the type, at any lifetime.

fn join<T>(list: &T) -> String
where
    for<'a> <&'a T as IntoIterator>::Item: Display,
    for<'b> &'b T: IntoIterator,
{
    let first = list.into_iter().next();
    let show = || first.map(|it| it.to_string()).unwrap_or_default();
    list.into_iter().fold(show(), |text, it| format!("{text} {it}"))
}

fn join_once<'x, T>(list: &'x T) -> String
where
    for<'a> &'a T: IntoIterator,
    <&'x T as IntoIterator>::Item: Display,
{
    list.into_iter().map(|it| it.to_string()).collect()
}

fn last<T>(list: &T) -> Option<&u8>
where
    for<'a> &'a T: IntoIterator<Item = &'a u8>,
    for<'a> <&'a T as IntoIterator>::IntoIter: DoubleEndedIterator,
{
    list.into_iter().rev().next()
}

fn cells<T>(rows: &T) -> usize
where
    for<'a> &'a T: IntoIterator,
    for<'a> <&'a T as IntoIterator>::Item: IntoIterator,
{
    rows.into_iter().map(|row| row.into_iter().count()).sum()
}

fn each<'x, T, F>(list: &'x T, mut visit: F)
where
    for<'a> &'a T: IntoIterator,
    F: FnMut(<&'x T as IntoIterator>::Item),
{
    for it in list {
        visit(it);
    }
}

// The bound can be passed on, whole or at one lifetime.

fn count_at<'a, T>(list: &'a T) -> usize
where
    &'a T: IntoIterator,
{
    list.into_iter().count()
}

fn count_twice<T>(list: &T) -> usize
where
    for<'b> &'b T: IntoIterator,
{
    count(list) + count_at(list)
}

struct Counted<T>
where
    for<'a> &'a T: IntoIterator,
{
    list: T,
}

trait Size {
    fn size(&self) -> usize;
}

impl<T> Size for Counted<T>
where
    for<'a> &'a T: IntoIterator,
{
    fn size(&self) -> usize {
        count(&self.list)
    }
}

// The trait can have the lifetime, and so can a supertrait.

trait Lends<'a> {
    type Item;

    fn lend(byte: &'a u8) -> Self::Item;
    fn take(item: Self::Item) -> &'a u8;
}

trait AlwaysLends: for<'a> Lends<'a> {}

struct Same;

impl<'a> Lends<'a> for Same {
    type Item = &'a u8;

    fn lend(byte: &'a u8) -> &'a u8 {
        byte
    }

    fn take(item: &'a u8) -> &'a u8 {
        item
    }
}

impl AlwaysLends for Same {}

fn round_trip<T: AlwaysLends>(byte: &u8) -> &u8 {
    let local = 0;
    T::lend(&local);
    T::take(T::lend(byte))
}

fn given<'x, T: for<'a> Lends<'a, Item = &'a u8>>(item: <T as Lends<'x>>::Item) -> &'x u8 {
    item
}

trait Pairs<'a, 'b> {
    type Pair;

    fn pair(first: &'a u8, second: &'b u8) -> Self::Pair;
    fn first(pair: Self::Pair) -> &'a u8;
}

impl<'a, 'b> Pairs<'a, 'b> for Same {
    type Pair = (&'a u8, &'b u8);

    fn pair(first: &'a u8, second: &'b u8) -> Self::Pair {
        (first, second)
    }

    fn first(pair: Self::Pair) -> &'a u8 {
        pair.0
    }
}

fn first_twice<T>(first: &u8) -> &u8
where
    for<'p, 'q> T: Pairs<'q, 'p>,
    for<'r, 's> <T as Pairs<'r, 's>>::Pair: Copy,
{
    let second = 2;
    let pair = T::pair(first, &second);
    T::first(pair);
    T::first(pair)
}

// What a field implies of a type under a binder needs no name for that binder's lifetime.

trait Streams {
    type Item<'a>;
}

struct Visitor<'x, T: Streams + 'x>(&'x dyn for<'a> Fn(T::Item<'a>));

// Each such value is dropped.

struct Counter(Cell<u32>);

struct Noted<'a>(&'a Counter);

impl Drop for Noted<'_> {
    fn drop(&mut self) {
        self.0.0.set(self.0.0.get() + 1);
    }
}

struct Notes<'a>(Noted<'a>, u8);

impl<'a> Iterator for Notes<'a> {
    type Item = Noted<'a>;

    fn next(&mut self) -> Option<Noted<'a>> {
        self.1 = self.1.checked_sub(1)?;
        Some(Noted(self.0.0))
    }
}

impl<'a> IntoIterator for &'a Counter {
    type Item = Noted<'a>;
    type IntoIter = Notes<'a>;

    fn into_iter(self) -> Notes<'a> {
        Notes(Noted(self), 2)
    }
}

fn main() {
    let mut list = vec![1u32, 2, 3];
    assert_eq!((count(&list), count(&[1u8]), sum(&list)), (3, 1, 6));
    bump(&mut list);
    assert_eq!(list, [4, 6, 8]);

    assert_eq!(join::<Vec<u32>>(&list), "4 4 6 8");
    assert_eq!(join_once(&list), "468");
    assert_eq!(last::<Vec<u8>>(&vec![1, 7]), Some(&7));
    assert_eq!(cells::<Vec<Vec<u8>>>(&vec![vec![1, 2], vec![3]]), 3);
    let mut total = 0;
    each(&list, |it| total += *it);
    assert_eq!(total, 18);

    let sized: &dyn Size = &Counted { list: [1u8, 2] };
    assert_eq!((count_twice(&list), sized.size()), (6, 2));

    assert_eq!(*round_trip::<Same>(&4), 4);
    assert_eq!((*given::<Same>(&5), *first_twice::<Same>(&6)), (5, 6));

    let counter = Counter(Cell::new(0));
    assert_eq!((count(&counter), counter.0.get()), (2, 3));
    assert_eq!(linear::count(&list), 3);
    two_calls::check();
}
