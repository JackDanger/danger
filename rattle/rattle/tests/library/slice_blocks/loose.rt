// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! `==`, `starts_with`, `ends_with` and `contains` on runs of every length around a block's.

use std::cell::Cell;

const LENGTHS: [usize; 12] = [95, 96, 127, 128, 129, 143, 144, 191, 255, 256, 257, 300];

/// Changes each element in turn, at each of a few alignments, and counts the wrong answers.
fn sweep<T: PartialEq + Copy>(name: &str, common: T, other: T) {
    let (mut checks, mut wrong) = (0u32, 0u32);
    let mut expect = |holds: bool| {
        checks += 1;
        wrong += !holds as u32;
    };
    for len in (0..=70).chain(LENGTHS) {
        for skip in [0, 1, 3] {
            let whole = vec![common; skip + len + 1];
            let mut changed = vec![common; len + 2];
            let left = &whole[skip..skip + len];
            expect(left == &changed[1..len + 1]);
            expect(left != &changed[..len + 1]);
            expect(!left.contains(&other));
            expect(left.contains(&common) == (len > 0));
            for at in 0..len {
                changed[at + 1] = other;
                let right = &changed[1..len + 1];
                expect(left != right);
                expect(right.contains(&other));
                expect(!right[..at].contains(&other) && !right[at + 1..].contains(&other));
                expect(!whole.starts_with(right) && !whole.ends_with(right));
                expect(right.starts_with(&left[..at]) && !right.starts_with(&left[..at + 1]));
                expect(right.ends_with(&left[at + 1..]) && !right.ends_with(&left[at..]));
                changed[at + 1] = common;
            }
        }
    }
    println!("{name}: {checks} checks, {wrong} wrong");
}

thread_local! {
    static CALLS: Cell<u32> = Cell::new(0);
}

/// It is as large as a scalar, and its `eq` counts its calls.
#[derive(Clone, Copy)]
struct Counted<T>(T);

impl<T: PartialEq> PartialEq for Counted<T> {
    fn eq(&self, other: &Self) -> bool {
        CALLS.with(|calls| calls.set(calls.get() + 1));
        self.0 == other.0
    }
}

#[derive(Clone, Copy)]
struct Byte(u8);

impl PartialEq for Byte {
    fn eq(&self, other: &Self) -> bool {
        CALLS.with(|calls| calls.set(calls.get() + 1));
        self.0 == other.0
    }
}

fn calls(work: impl FnOnce() -> bool) -> (bool, u32) {
    CALLS.with(|calls| calls.set(0));
    let answer = work();
    (answer, CALLS.with(|calls| calls.get()))
}

fn count_calls<T: PartialEq + Copy>(name: &str, common: T, other: T) {
    let left = vec![common; 200];
    let mut right = left.clone();
    right[20] = other;
    println!(
        "{name}: {:?} {:?} {:?} {:?} {:?} {:?}",
        calls(|| left == right),
        calls(|| left == left.clone()),
        calls(|| right.contains(&other)),
        calls(|| left.contains(&other)),
        calls(|| left.starts_with(&right[..150])),
        calls(|| left.ends_with(&right[10..])),
    );
}

fn main() {
    sweep("u8", 0u8, 0x80);
    sweep("i8", -1i8, 0x7f);
    sweep("bool", false, true);
    sweep("u16", 0x0100u16, 0x0001);
    sweep("i16", i16::MIN, 0);
    sweep("u32", 7u32, 7 | 1 << 31);
    sweep("i32", -1i32, 0xffff);
    sweep("char", 'a', '\u{10061}');
    sweep("f32", 1.5f32, -1.5);
    sweep("u64", 7u64, 7 | 1 << 32);
    sweep("i64", i64::MIN, 0);
    sweep("usize", usize::MAX, usize::MAX >> 1);
    sweep("isize", 1isize, 1 | 1 << 31);
    sweep("f64", 1.0f64, 1.0 + f64::EPSILON);
    sweep("u128", 1u128, 1 | 1 << 64);
    sweep("pair", (1u8, 2u8), (1, 3));
    sweep("option", Some(1u8), None);
    sweep("reference", &1u64, &2);

    // A float's `==` isn't that of its bits.
    let (zeros, negative_zeros, nans) = ([0.0f64; 100], [-0.0f64; 100], [f64::NAN; 100]);
    println!("{} {} {}", zeros == negative_zeros, nans == nans, nans.contains(&f64::NAN));
    let (zeros, negative_zeros, nans) = ([0.0f32; 100], [-0.0f32; 100], [f32::NAN; 100]);
    println!("{} {} {}", zeros == negative_zeros, nans == nans, zeros.contains(&-0.0));

    let mut array = [3u8; 200];
    println!("{}", array == [3; 200]);
    array[199] = 4;
    println!("{} {}", array == [3; 200], array.contains(&4));

    count_calls("byte", Byte(1), Byte(2));
    count_calls("u8", Counted(1u8), Counted(2));
    count_calls("u16", Counted(1u16), Counted(2));
    count_calls("u32", Counted(1u32), Counted(2));
    count_calls("u64", Counted(1u64), Counted(2));
    count_calls("reference", &Byte(1), &Byte(2));
    count_calls("option", Some(Byte(1)), Some(Byte(2)));
}
