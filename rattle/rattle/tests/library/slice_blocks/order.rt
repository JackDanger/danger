// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! `<`, `cmp` and `partial_cmp` on runs of every length around a block's.

use std::cell::Cell;
use std::cmp::Ordering;

/// Raises each element in turn, and lowers a later one, and counts the wrong answers.
fn sweep<T: PartialOrd + Copy>(name: &str, low: T, middle: T, high: T) {
    let (mut checks, mut wrong) = (0u32, 0u32);
    let mut expect = |left: &[T], right: &[T], wanted: Ordering| {
        checks += 1;
        wrong += (PartialOrd::partial_cmp(&left, &right) != Some(wanted)) as u32;
    };
    let (whole, mut changed) = ([middle; 402], [middle; 402]);
    for len in (0..=100).chain([127, 128, 143, 144, 145, 160, 272, 300, 400]) {
        let left = &whole[1..len + 1];
        expect(left, &changed[..len], Ordering::Equal);
        expect(left, &changed[..len + 1], Ordering::Less);
        expect(&whole[..len + 1], &changed[..len], Ordering::Greater);
        for at in 0..len {
            changed[at] = high;
            changed[at + 1] = low;
            expect(left, &changed[..len], Ordering::Less);
            expect(&changed[..at + 1], left, Ordering::Greater);
            changed[at] = low;
            changed[at + 1] = high;
            expect(left, &changed[..len + 1], Ordering::Greater);
            changed[at] = middle;
            changed[at + 1] = middle;
        }
    }
    println!("{name}: {checks} checks, {wrong} wrong");
}

fn first_differences<T: Ord + Copy>(low: T, high: T) -> u32 {
    let left = vec![low; 300];
    let mut found = 0;
    for at in 0..300 {
        let mut right = left.clone();
        right[at] = high;
        found += (left.cmp(&right) == Ordering::Less && right.cmp(&left) == Ordering::Greater) as u32;
    }
    found
}

thread_local! {
    static CALLS: Cell<u32> = Cell::new(0);
}

/// It is as large as a scalar, it counts its comparisons, and its `eq` disagrees with its order.
#[derive(Clone, Copy)]
struct Counted<T>(T);

impl<T: Ord> PartialEq for Counted<T> {
    fn eq(&self, _other: &Self) -> bool {
        CALLS.with(|calls| calls.set(calls.get() + 1000));
        true
    }
}

impl<T: Ord> Eq for Counted<T> {}

impl<T: Ord> PartialOrd for Counted<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Ord> Ord for Counted<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        CALLS.with(|calls| calls.set(calls.get() + 1));
        self.0.cmp(&other.0)
    }
}

fn count_calls<T: Ord + Copy>(low: T, high: T) {
    let left = vec![Counted(low); 200];
    let mut right = left.clone();
    right[50] = Counted(high);
    let is_less = left < right;
    let for_less = CALLS.with(|calls| calls.replace(0));
    let order = right.cmp(&left);
    println!("{is_less} {for_less} {order:?} {}", CALLS.with(|calls| calls.replace(0)));
}

fn main() {
    sweep("u8", 0u8, 0x7f, 0x80);
    sweep("i8", -1i8, 0, 1);
    sweep("u16", 0x00ffu16, 0x0100, 0x0101);
    sweep("i32", i32::MIN, -1, 0);
    sweep("char", 'a', 'é', '\u{10000}');
    sweep("u64", 1u64, 1 << 32, 1 << 63);
    sweep("isize", -5isize, 5, isize::MAX);
    sweep("f32", -1.0f32, 0.0, f32::INFINITY);
    sweep("f64", f64::MIN, -0.5, 0.5);
    sweep("u128", 1u128, 1 << 64, 1 << 127);
    sweep("pair", (1u8, 1u8), (1, 2), (2, 0));
    println!("{} {} {}", first_differences(1u8, 2), first_differences(false, true), first_differences(-1i64, 0));

    // A NaN has no order, and the two zeros tie.
    let (zeros, mut others) = ([0.0f64; 100], [-0.0f64; 100]);
    println!("{:?}", zeros.partial_cmp(&others));
    others[70] = f64::NAN;
    others[71] = 1.0;
    println!("{:?} {:?}", zeros.partial_cmp(&others), others.partial_cmp(&others));

    count_calls(1u8, 2);
    count_calls(1u16, 2);
    count_calls(1u32, 2);
    count_calls(1u64, 2);
}
