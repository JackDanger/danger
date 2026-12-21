// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parameters that are read where the caller has them.

use std::hint::black_box;
use std::ops::Add;

#[derive(Clone, Copy)]
struct Big {
    words: [u64; 20],
    tag: u8,
}

#[derive(Clone, Copy)]
enum Either {
    Left(Big),
    Right(u8),
}

impl Add for Big {
    type Output = u64;

    fn add(self, other: Big) -> u64 {
        self.words[0] + other.words[19] + self.tag as u64
    }
}

fn big(n: u64) -> Big {
    Big { words: [n; 20], tag: n as u8 }
}

#[inline(never)]
fn tag(it: Big) -> u8 {
    it.tag
}

#[inline(never)]
fn passes_on(it: Big, times: u32) -> u64 {
    if times == 0 { it.words[3] } else { passes_on(it, times - 1) + tag(it) as u64 }
}

#[inline(never)]
fn which(it: Either) -> u64 {
    match it {
        Either::Left(inner) => inner.words[7],
        Either::Right(byte) => byte as u64,
    }
}

// The caller's variable changes while the callee still has its old value.
#[inline(never)]
fn overwrites(old: Big, place: &mut Big) -> u64 {
    *place = big(9);
    let seen = old.words[0];
    *place = old;
    place.tag = 1;
    seen + old.tag as u64
}

#[inline(never)]
fn assigns(mut it: Big) -> u8 {
    it = Big { words: it.words, tag: it.tag + 1 };
    it.tag
}

#[inline(never)]
fn small_result(a: Big, b: Big) -> (u64, u64, u64) {
    (a.words[0], b.words[0], a + b)
}

#[inline(never)]
fn wrap<T>(it: T) -> Option<T> {
    Some(it)
}

#[inline(never)]
fn swap<A, B>(pair: (A, B)) -> (B, A) {
    (pair.1, pair.0)
}

#[inline(never)]
fn rotate<T>(a: T, b: T, c: T) -> (T, T, T) {
    (b, c, a)
}

#[inline(never)]
fn plus<A: Add<B>, B>(a: A, b: B) -> A::Output {
    a + b
}

#[inline(never)]
fn same<T: PartialEq + Drop>(a: T, b: T) -> bool {
    a == b
}

#[inline(never)]
fn call<A, R, F: FnOnce(A) -> R>(function: F, argument: A) -> R {
    function(argument)
}

#[inline(never)]
fn or<T: Drop>(it: Option<T>, other: T) -> T {
    match it {
        Some(inner) => inner,
        None => other,
    }
}

#[inline(never)]
fn put<T: Drop>(place: &mut T, value: T) {
    *place = value;
}

#[inline(never)]
fn depth() -> usize {
    let byte = 0u8;
    black_box(&byte) as *const u8 as usize
}

#[inline(never)]
fn last(bytes: [u8; 100_000]) -> usize {
    let Some(byte) = black_box(Some(tag(big(1)))) else { return 0 };
    takes(bytes) + byte as usize
}

#[inline(never)]
fn takes(bytes: [u8; 100_000]) -> usize {
    black_box(depth()).min(1) + bytes[99_999] as usize
}

fn main() {
    println!("{} {}", tag(big(3)), passes_on(big(2), 4));
    println!("{} {}", which(Either::Left(big(5))), which(Either::Right(6)));
    let mut place = big(4);
    println!("{} {} {}", overwrites(place, &mut place), place.words[1], place.tag);
    println!("{} {:?}", assigns(big(7)), small_result(big(1), big(2)));

    println!("{:?} {:?} {:?}", wrap(1u8), wrap(()), wrap("text".to_string()));
    let mut pair = (1u64, 2u64);
    pair = swap(pair);
    println!("{:?} {:?}", pair, swap(((), [3u16; 3])));
    let mut three = ([1u32; 9], [2u32; 9], [3u32; 9]);
    three = rotate(three.0, three.1, three.2);
    println!("{} {} {}", three.0[8], three.1[0], three.2[4]);
    println!("{} {} {} {}", plus(1u8, 2u8), plus(1.5f32, 2.0f32), plus(1u128 << 70, 1), plus(big(1), big(2)));
    println!("{} {}", same((), ()), same(vec![1u8], vec![2u8]));
    println!("{} {:?}", call(|n: u16| n + 1, 4), call(|(): ()| (), ()));
    let captured = big(8);
    println!("{}", call(move |other: Big| captured + other, big(1)));
    println!("{} {}", or(Some(1i8), 2), or(None, "other".to_string()));
    let mut text = "old".to_string();
    put(&mut text, "new".to_string());
    println!("{} {}", text, last([7; 100_000]));
}
