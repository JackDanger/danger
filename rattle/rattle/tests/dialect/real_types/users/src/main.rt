// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use makers::{
    ADDER_SIZE, Store, Tag, above, adder, borrowed, boxed, byte, doubled, large, open, sorted, tags,
};
use std::any::Any;
use std::future::Future;
use std::task::{Context, Poll, Waker};

fn width<T: Tag>(_: T) -> usize {
    T::WIDTH
}

/// Its real type is another crate's hidden one.
fn first_tag() -> impl Tag {
    tags()[0]
}

fn anything() -> impl Any {
    2u8
}

fn is_byte<T: Any>(value: &T) -> bool {
    (value as &dyn Any).is::<u8>()
}

fn three() -> impl Iterator<Item = u8> {
    0..3
}

/// A header needs its length before any real type is known.
const COUNTERS: [fn() -> usize; 2] = [|| three().count(), || 1];

struct Counts([u8; COUNTERS.len()]);

static ADD_TWO: &(dyn Fn(u16) -> u16 + Sync) = &adder(2);

struct Room([u8; ADDER_SIZE]);

async fn summary(rows: &[u8]) -> Option<impl PartialEq<(bool, u8, usize)>> {
    let store = open(rows).await?.with(2).with(3);
    let is_one = store.first().to_string() == "1";
    Some((is_one, store.all().sum::<u8>(), store.count().await))
}

fn poll_once<F: Future>(future: F) -> Poll<F::Output> {
    let pinned = std::pin::pin!(future);
    pinned.poll(&mut Context::from_waker(Waker::noop()))
}

fn main() -> u8 {
    let mut tag = first_tag();
    let second = tag.both()[1].number();
    tag = Tag::NONE;

    let mut rest = {
        let unused = 0;
        large(&[1, 2, 3], &unused)
    };
    let checks = [
        second == 9 && tag.number() == 0 && width(tag) == 7,
        sorted().into_iter().next().map(|it| it.number()) == Some(4),
        *borrowed(&3) == 3,
        boxed().number() == 6,
        rest.peek() == Some(&2),
        doubled(1..3).len() == 2 && doubled(1..3).next_back() == Some(4),
        (above(1).0)(&2),
        (&byte() as &dyn Any).downcast_ref::<u8>() == Some(&1),
        is_byte(&byte()) && is_byte(&anything()),
        (Box::new(anything()) as Box<dyn Any>).is::<u8>(),
        COUNTERS[0]() == 3 && Counts([0; 2]).0.len() == 2,
        ADD_TWO(1) == 3 && Room([0; 2]).0.len() == 2,
        matches!(poll_once(summary(&[1])), Poll::Ready(Some(it)) if it == (true, 9, 3)),
    ];

    for index in 0..checks.len() {
        if !checks[index] {
            return index as u8 + 1;
        }
    }
    0
}
