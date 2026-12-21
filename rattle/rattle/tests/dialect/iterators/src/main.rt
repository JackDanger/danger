// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops and iterators, with no proof written. The status is that of the first check to fail.

#![dialect(Rust)]

use core::iter::Peekable;
use core::slice;

/// The items, read as a decimal number.
fn number<I: IntoIterator<Item = u32>>(digits: I) -> u32 {
    let mut value = 0;
    for digit in digits {
        value = value * 10 + digit;
    }
    value
}

fn counted_loops() -> bool {
    let mut pairs = 0;
    'rows: for row in 0..4u8 {
        for column in row..255 {
            if column == 4 {
                continue 'rows;
            }
            pairs += 1;
        }
    }

    // Neither the variable nor the bound is the loop's own state.
    let (mut end, mut steps) = (3, 0);
    for mut index in 0..end {
        index += 10;
        end += index;
        steps += 1;
    }
    pairs == 10 && steps == 3 && end == 36
}

fn ranges() -> bool {
    number((1..=4).rev()) == 4321
        && number((1..).step_by(3).take(3)) == 147
        && number((0..8).step_by(3).rev()) == 630
        && (254..=255u8).count() == 2
        && (-1..=1).sum::<i32>() == 0
}

fn characters_skip_surrogates() -> bool {
    ('\u{d7ff}'..='\u{e000}').count() == 2
}

fn adapters(digits: &[u32]) -> bool {
    let mut calls = 0;
    let doubled = number(digits.iter().filter(|&&digit| digit < 4).map(|digit| {
        calls += 1;
        digit * 2
    }));

    let weighted =
        digits.iter().enumerate().skip(1).rev().map(|(index, digit)| index as u32 * digit);
    let rises = digits.windows(2).filter(|pair| pair[0] < pair[1]).count();
    let sums = digits.iter().zip(1..3u32).rev().map(|(left, right)| left + right);

    (doubled, calls) == (622, 3)
        && number(weighted) == 381
        && rises == 1
        && number(sums.chain([9])) == 349
}

fn consumers(digits: &[u32]) -> bool {
    digits.iter().sum::<u32>() == 9
        && digits.iter().position(|&digit| digit == 4) == Some(2)
        && digits.iter().copied().max() == Some(4)
        && (0..4).min_by_key(|&index| digits[index]) == Some(1)
        && (0..4).max_by_key(|&index| digits[index] % 2) == Some(3)
}

fn first_even(items: &mut [u32]) -> Option<&mut u32> {
    items.iter_mut().find(|item| **item % 2 == 0)
}

fn mutation() -> bool {
    let mut grid = [[1, 2], [3, 4]];
    for row in &mut grid {
        for (index, cell) in row.iter_mut().enumerate() {
            *cell += 2 * index as u32;
        }
    }
    if let Some(cell) = first_even(&mut grid[0]) {
        *cell = 9;
    }

    // This loan ends at its last use, and not where the iterator is dropped.
    let mut cells = grid[1].iter_mut();
    if let Some(cell) = cells.next_back() {
        *cell += 1;
    }
    number(grid.into_iter().flatten()) == 1937
}

struct Counted<'a>(&'a mut u32);

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

fn early_exit_drops_the_rest() -> bool {
    let (mut first, mut second) = (0, 0);
    for _item in [Counted(&mut first), Counted(&mut second)] {
        break;
    }
    first == 1 && second == 1
}

/// The length of each run of equal items.
struct Runs<'a> {
    items: Peekable<slice::Iter<'a, u32>>,
}

impl Iterator for Runs<'_> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        let first = self.items.next()?;
        let mut length = 1;
        while self.items.peek() == Some(&first) {
            self.items.next();
            length += 1;
        }
        Some(length)
    }
}

fn own_iterator() -> bool {
    let items = [7, 7, 1, 2, 2, 2];
    number(Runs { items: items.iter().peekable() }.map(|length| length + 1)) == 324
}

fn main() -> u8 {
    let digits = [3, 1, 4, 1];
    let checks = [
        counted_loops(),
        ranges(),
        characters_skip_surrogates(),
        adapters(&digits),
        consumers(&digits),
        mutation(),
        early_exit_drops_the_rest(),
        own_iterator(),
    ];

    match checks.iter().position(|&passes| !passes) {
        Some(index) => index as u8 + 1,
        None => 0,
    }
}
