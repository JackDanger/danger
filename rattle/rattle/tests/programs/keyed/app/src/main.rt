// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A client never states those invariants, even for its own types that hold them.

use pairs::{Build, Cached, Distinct, Key, Pair, Seeded};

#[derive(Drop)]
struct Fixed {
    pair: Pair<u8, bool>,
    cached: Cached<u8>,
}

#[derive(Drop)]
struct Noted<A, B> {
    first: Pair<u8, A>,
    second: Option<Pair<u8, B>>,
}

#[derive(Drop)]
#[keyed_by(Key)]
struct Keyed<K: Key> {
    cached: Cached<K>,
}

#[derive(Drop)]
struct Entry<T> {
    priority: u8,
    item: T,
}

impl<T> Key for Entry<T> {
    ghost key_of = { λ it. it.priority };

    fn key(&self) -> u8 {
        self.priority
    }
}

#[derive(Drop)]
struct Queue<T> {
    entries: Pair<Entry<T>, ()>,
}

struct Counting<I: Iterator, V> {
    items: I,
    pair: Pair<u8, V>,
}

fn counted<I: Iterator, V>(it: &Counting<I, V>) -> bool {
    it.pair.is_sorted()
}

fn fixed(it: &mut Fixed) -> bool
    ensures { result ≡ true }
{
    it.pair.raise(it.cached.key());
    it.pair.low <= it.pair.high
}

fn noted<A, B>(it: &Noted<A, B>) -> bool
    ensures { result ≡ true }
{
    match &it.second {
        Some(second) => second.is_sorted(),
        None => it.first.is_sorted(),
    }
}

fn keyed<K: Key>(it: &Keyed<K>) -> u8
    ensures { result ≡ K-Key.key_of it.now.cached }
{
    it.cached.key()
}

fn queued<T: Drop>(a: T, b: T) -> bool
    ensures { result ≡ true }
{
    let (a, b) = (Entry { priority: 2, item: a }, Entry { priority: 1, item: b });
    let queue = Queue { entries: Pair::new(a, b, ()) };
    queue.entries.low.priority <= queue.entries.high.priority
}

fn captured<K: Key>(pair: &Pair<K, u8>) -> bool {
    let check = || pair.is_sorted();
    check()
}

fn shortened<'a>(pair: Pair<u8, &'static u8>) -> Pair<u8, &'a u8> {
    pair
}

fn sorted<K: Key>(a: K, b: K) -> Pair<K, ()> {
    Pair::new(a, b, ())
}

fn descending() -> bool
    ensures { result ≡ true }
{
    let pair = sorted::<pairs::Descending>(1, 2);
    pair.high <= pair.low
}

#[derive(Drop)]
struct Five;

impl Build for Five {
    type State = u8;

    ghost start = { 5 };

    fn build(&self) -> u8 {
        5
    }
}

#[derive(Drop)]
struct Table<B: Build> {
    seeded: Seeded<B>,
}

fn begun<B: Build + Drop>(table: &mut Table<B>) -> bool
    ensures { result ≡ true }
{
    table.seeded.begin().agrees()
}

fn main() -> u8
    ensures { result ≡ 7 }
{
    let mut whole = Fixed { pair: Pair::new(3, 1, true), cached: Cached::new(9) };
    let notes = Noted { first: Pair::new(2, 1, true), second: Some(Pair::new(4, 5, 6u8)) };
    captured(&Pair::new(1u8, 2, 3));
    shortened(Pair::new(1, 2, &3));
    Distinct::new(1u8, 2);

    if !begun(&mut Table { seeded: Seeded::new(Five) }) {
        return 0;
    }
    if fixed(&mut whole) && noted(&notes) && queued(true, false) && descending() {
        keyed(&Keyed { cached: Cached::new(7u8) })
    } else {
        0
    }
}
