// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Slice and string patterns, and guards on alternatives. It exits with 0.

const fn sum(numbers: &[u8]) -> u8 {
    match numbers {
        [] => 0,
        [first, rest @ ..] => *first + sum(rest),
    }
}

const SIX: u8 = sum(&[1, 2, 3]);

fn reverse(mut digits: &mut [u8]) {
    while let [first, middle @ .., last] = digits {
        *first = core::mem::replace(last, *first);
        digits = middle;
    }
}

fn fill_gap(cells: &mut [Option<u8>]) {
    match *cells {
        [Some(low), ref mut gap @ None, Some(high), ..] if low < high => *gap = Some(low + 1),
        _ => {}
    }
}

fn slices() -> bool {
    let (mut digits, mut cells) = ([1, 2, 3, 4, 5], [Some(1), None, Some(3)]);
    let [first, .., last] = &mut digits;
    *first += *last - 5;
    reverse(&mut digits);
    fill_gap(&mut cells);

    match (&digits[0..5], &cells[0..3]) {
        ([5, 4, .., 2, 1], [_, Some(2), _]) => SIX == 6,
        _ => false,
    }
}

fn two_boxes() -> [Box<u8>; 2] {
    [Box::new(1), Box::new(2)]
}

/// A `ref` keeps the temporary that it borrows from.
fn extends() -> bool {
    let [ref all @ ..] = two_boxes()[..];
    *all[1] == 2
}

const EXIT: &str = "exit";

fn command(name: &str, argument: &[u8]) -> u8 {
    match (name, argument) {
        (EXIT | "quit", b"") => 1,
        ("read", b"-") => 2,
        ("read", [b'-', ..]) => 3,
        _ => 0,
    }
}

fn strings() -> bool {
    command("exit", b"") == 1
        && command("read", b"-") == 2
        && command("read", b"--") == 3
        && command("ready", b"-") == 0
}

/// The guard runs for each alternative, and only the one that passes is moved.
fn guards() -> bool {
    let mut seen = 0;
    let mut is_even = |number: u8| {
        seen = seen * 10 + number;
        number % 2 == 0
    };

    match (Box::new(1), Box::new(2), Box::new(4)) {
        (it, _, _) | (_, it, _) | (_, _, it) if is_even(*it) => *it == 2 && seen == 12,
        _ => false,
    }
}

fn same<T>(reference: &T) -> &T {
    reference
}

/// The end of a guard's own temporary doesn't end the one that is being matched.
fn guard_with_temporary(number: u8) -> bool {
    match same(&Some(number)) {
        Some(_) if same(&(number, 0)).0 == 1 => true,
        _ => false,
    }
}

fn size(number: i8) -> u8 {
    match number {
        ..-1 => 0,
        (..=0) => 1,
        1..5 => 2,
        large @ 5.. => large as u8,
    }
}

fn ranges() -> bool {
    size(-2) == 0 && size(-1) == 1 && size(4) == 2 && size(5) == 5 && size(127) == 127
}

fn main() -> u8 {
    !(ranges() && slices() && extends() && strings() && guards() && guard_with_temporary(1)) as u8
}
