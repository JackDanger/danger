// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A value whose type a `for<..>` bound leaves open holds the borrows that it was made from.

#![dialect(Rust)]

trait Lends<'a> {
    type Item;

    fn lend(byte: &'a u8) -> Self::Item;
    fn take(item: Self::Item) -> &'a u8;
}

fn past_its_scope<T: for<'a> Lends<'a>>() -> u8 {
    let item;
    {
        let byte = 1;
        item = T::lend(&byte);
    }
    *T::take(item)
}

fn in_a_list<T: for<'a> Lends<'a>>() -> Option<u8> {
    let mut items = Vec::new();
    {
        let byte = 1;
        items.push(T::lend(&byte));
    }
    Some(*T::take(items.pop()?))
}

fn changed<T>(list: &mut T, change: fn(&mut T))
where
    for<'a> &'a T: IntoIterator,
{
    let mut items = (&*list).into_iter();
    change(list);
    items.next();
}

fn dropped_last<T>(list: T)
where
    for<'a> &'a T: IntoIterator,
{
    let items;
    let moved = list;
    items = (&moved).into_iter();
}

fn nested<T>(rows: T) -> usize
where
    for<'a> &'a T: IntoIterator,
    for<'a> <&'a T as IntoIterator>::Item: IntoIterator,
{
    let row = (&rows).into_iter().next().unwrap().into_iter();
    drop(rows);
    row.count()
}

fn captured<T: for<'a> Lends<'a>>(short: &u8) -> &'static u8 {
    let item = T::lend(short);
    let take = move || T::take(item);
    take()
}

fn passed<T: for<'a> Lends<'a>>(short: &u8) -> &'static u8 {
    let take = |item| T::take(item);
    take(T::lend(short))
}

fn take_at<'x, T: Lends<'x>>(item: T::Item) -> &'x u8 {
    T::take(item)
}

fn through_a_call<T: for<'a> Lends<'a>>(short: &u8) -> &'static u8 {
    take_at::<T>(T::lend(short))
}

struct Held<'x, T: Lends<'x>>(T::Item);

fn in_a_field<T: for<'a> Lends<'a>>(short: &u8) -> Held<'static, T> {
    Held(T::lend(short))
}

fn keep<X: 'static>(kept: X) {}

fn kept<T: 'static + for<'a> Lends<'a>>(short: &u8) {
    keep(T::lend(short));
}

trait Pairs<'a, 'b> {
    type Pair;

    fn pair(first: &'a u8, second: &'b u8) -> Self::Pair;
    fn second(pair: Self::Pair) -> &'b u8;
}

fn swapped<T>(first: &u8) -> &u8
where
    for<'p, 'q> T: Pairs<'q, 'p>,
{
    let second = 2;
    T::second(T::pair(first, &second))
}
