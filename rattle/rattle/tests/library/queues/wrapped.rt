// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Extending, comparing and searching queues that wrap at every place.

use std::cell::Cell;
use std::collections::VecDeque;

/// It holds `0..len`, and at least the first `before` of those were pushed at the front.
fn wrapped(room: usize, before: usize, len: usize) -> VecDeque<u64> {
    let mut queue = VecDeque::with_capacity(room);
    for value in (0..before).rev() {
        queue.push_front(value as u64);
    }
    for value in before..len {
        queue.push_back(value as u64);
    }
    queue
}

fn counts_to(queue: &VecDeque<u64>, len: usize) -> bool {
    queue.len() == len
        && queue
            .iter()
            .enumerate()
            .all(|(index, value)| *value == index as u64)
}

/// It gives numbers up to `end`, promises `hint` of them, and counts the calls after its end.
struct Hinting<'a> {
    next: u64,
    end: u64,
    hint: usize,
    ended: &'a Cell<u32>,
}

impl Iterator for Hinting<'_> {
    type Item = u64;

    fn next(&mut self) -> Option<u64> {
        if self.next == self.end {
            self.ended.set(self.ended.get() + 1);
            return None;
        }
        self.next += 1;
        Some(self.next - 1)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.hint, None)
    }
}

fn extends() -> u32 {
    let numbers: Vec<u64> = (0..200).collect();
    let mut wrong = 0;
    for len in 0..12 {
        for before in 0..=len {
            for more in [0, 1, 5, 12, 70] {
                let end = len + more;

                let mut queue = wrapped(16, before, len);
                queue.extend(numbers[len..end].iter().copied());
                wrong += !counts_to(&queue, end) as u32;

                let mut queue = wrapped(16, before, len);
                queue.extend(&numbers[len..end]);
                wrong += !counts_to(&queue, end) as u32;

                for hint in [0, more / 2, more, more + 3] {
                    let ended = Cell::new(0);
                    let mut queue = wrapped(16, before, len);
                    queue.extend(Hinting {
                        next: len as u64,
                        end: end as u64,
                        hint,
                        ended: &ended,
                    });
                    wrong += (!counts_to(&queue, end) || ended.get() != 1) as u32;
                }
            }
        }
    }
    wrong
}

fn compares() -> u32 {
    let mut wrong = 0;
    for len in [0, 1, 2, 7, 40, 70] {
        for before in 0..=len {
            let queue = wrapped(80, before, len);
            wrong += (queue != wrapped(90, len - before, len)) as u32;
            wrong += (queue == wrapped(80, before, len + 1)) as u32;
            wrong += queue.contains(&(len as u64)) as u32;
            for changed in 0..len {
                let mut other = wrapped(90, len / 3, len);
                other[changed] = 1000;
                wrong += (queue == other) as u32;
                wrong += !queue.contains(&(changed as u64)) as u32;
                wrong += other.contains(&(changed as u64)) as u32;
            }
        }
    }
    wrong
}

struct Counted<'a>(u64, &'a Cell<u32>);

impl PartialEq for Counted<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.1.set(self.1.get() + 1);
        self.0 == other.0
    }
}

fn counted(before: usize, changed: u64, calls: &Cell<u32>) -> VecDeque<Counted<'_>> {
    let mut queue = VecDeque::with_capacity(50);
    for value in wrapped(50, before, 40).into_iter().rev() {
        queue.push_front(Counted(if value == changed { 1000 } else { value }, calls));
    }
    queue.rotate_left(before);
    queue.rotate_right(before);
    queue
}

fn main() {
    println!("{} {}", extends(), compares());

    let calls = Cell::new(0);
    let is_equal = counted(5, 100, &calls) == counted(30, 33, &calls);
    println!("{is_equal} {}", calls.get());
    let is_there = counted(12, 100, &calls).contains(&Counted(20, &calls));
    println!("{is_there} {}", calls.get());

    let mut texts: VecDeque<String> = VecDeque::new();
    texts.push_front(String::from("a"));
    texts.extend(
        ["b", "c", "d", "e", "f"]
            .iter()
            .map(|text| text.to_string()),
    );
    let mut units: VecDeque<()> = VecDeque::new();
    units.extend([(); 9]);
    println!("{texts:?} {}", units.len());

    let (even, odd): (VecDeque<u8>, VecDeque<u8>) = (0..7).partition(|value| value % 2 == 0);
    println!("{even:?} {odd:?}");
}
