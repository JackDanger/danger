// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `{:?}` shows of iterators, and of a failed conversion between integers.

#![dialect(Rust)]

use std::collections::{HashMap, VecDeque};
use std::fmt::Debug;
use std::iter;
use std::num::{NonZeroI16, NonZeroU8};
use std::path::Path;

/// Shows it before and after a step.
fn step<I: Iterator + Debug>(mut items: I) {
    println!("{items:?}");
    items.next();
    println!("{items:?}");
}

fn adapters(items: &[u8]) {
    step(items[..0].iter().chain(items));
    step(items.iter().cloned());
    step(items.iter().copied());
    step(items.iter().cycle());
    step(items.iter().enumerate());
    step(items.iter().filter(|item| **item > 1));
    step(items.iter().filter_map(|item| item.checked_sub(2)));
    step([[1, 2], [3, 4]].iter().flatten());
    step(items.iter().fuse());
    step(items.iter().inspect(|_| ()));
    step(items.iter().map(|item| item));
    step(items.iter().map_while(Some));
    step(items.iter().rev());
    step(
        items.iter().scan(0, |count, item| {
            *count += 1;
            Some(item)
        }),
    );
    step(items.iter().skip(1));
    step(items.iter().rev().skip(1));
    step([1, 2].iter_mut().skip(1));
    step([1, 2].iter_mut().enumerate().skip(1));
    step("ab".bytes().skip(1));
    step("ab".chars().skip(1));
    step(items.iter().skip_while(|item| **item < 2));
    step(items.iter().step_by(2));
    step((0..10).step_by(3));
    step(items.iter().take(2));
    step(items.iter().take_while(|item| **item < 1));
    step(items.iter().filter(|_| true).zip("ab".chars()));

    let mut peekable = items.iter().peekable();
    peekable.peek();
    step(peekable);
    println!("{:#?}", items.iter().enumerate().skip(1));
}

fn sources(items: &[u8]) {
    step(iter::empty::<u8>());
    step(iter::from_fn(|| Some(1)));
    step(iter::once_with(|| 1));
    step(iter::repeat(1));
    step(iter::repeat_n(1, 1));
    step(iter::repeat_with(|| 1));
    step(iter::successors(Some(1u8), |item| item.checked_add(1)));
    step(Some(1).into_iter());
    step([1, 2].into_iter());
    step("ab".bytes());
    step(char::decode_utf16([0xd800, 1]));
    step(items.chunks(2));
    step(items.chunks_exact(2));
    step(items.rchunks(2));
    step(items.rchunks_exact(2));
    step(items.windows(2));
    step(items.array_windows::<2>());
    step(items.chunk_by(|left, right| left == right));
    step(items.split(|item| *item == 2));
    step(items.split_inclusive(|item| *item == 2));
    step(VecDeque::from([1, 2]).iter_mut());
    step(Path::new("a/b").iter());
    step(Path::new("a/b").ancestors());
    println!("{:?} {:?}", std::future::pending::<u8>(), std::future::ready(1));
}

/// An adapter can be shown over any of the library's iterators.
fn any_source(items: &mut [u8]) {
    let mut map = HashMap::from([(1, 2)]);
    let shown = [
        format!("{:?}", items.chunks_mut(2).skip(1)),
        format!("{:?}", map.iter_mut().skip(1)),
        format!("{:?}", map.into_keys().skip(1)),
        format!("{:?}", "a b".rsplit(' ').skip(1)),
    ];
    println!("{}", shown.iter().all(|text| text.starts_with("Skip { iter: ")));
}

fn conversions() {
    let errors = [
        u8::try_from(300u32).unwrap_err(),
        u8::try_from(-1i8).unwrap_err(),
        i8::try_from(200u8).unwrap_err(),
        i8::try_from(-200i32).unwrap_err(),
        i64::try_from(u128::MAX).unwrap_err(),
        usize::try_from(i128::MIN).unwrap_err(),
        NonZeroU8::try_from(0).unwrap_err(),
        NonZeroU8::try_from(NonZeroI16::MIN).unwrap_err(),
        NonZeroU8::try_from(NonZeroI16::MAX).unwrap_err(),
    ];
    for error in errors {
        println!("{error:>40} {error:?} {}", error == errors[0]);
    }
}

fn main() {
    let mut items = [1, 2, 3];
    adapters(&items);
    sources(&items);
    any_source(&mut items);
    conversions();
}
