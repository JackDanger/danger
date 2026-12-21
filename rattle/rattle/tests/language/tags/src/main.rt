// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts and derived comparisons that go by a variant's position.

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Slope {
    Down = -1,
    Flat,
    Up,
}

#[derive(Drop)]
#[repr(u8)]
enum Last {
    Nearly = 254,
    Quite,
}

#[derive(Clone, Copy)]
enum Coin {
    Penny = 1,
    Nickel = 5,
}

/// Only a cast or a pattern uses it up.
enum Ticket {
    Single,
    Return,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Escape,
    Letter(u8),
    Enter,
    Function(u8, bool),
}

fn number(ticket: Ticket) -> u8 {
    ticket as u8
}

fn casts() -> bool {
    let (down, up, last, coin) = (Slope::Down, Slope::Up, Last::Quite, Coin::Nickel);
    down as i8 == -1
        && up as i64 == 1
        && last as u8 == 255
        && coin as u8 == 5
        && number(Ticket::Return) == 1
}

fn note<'a>(seen: &mut &'a u8, value: &'a u8) -> Coin {
    *seen = value;
    Coin::Nickel
}

/// A cast's operand keeps its temporaries to the end of the statement.
fn keeps_temporaries() -> bool {
    let mut seen = &0;
    let sum = note(&mut seen, &number(Ticket::Return)) as u8 + *seen;
    sum == 6
}

fn is_ascending<T: Ord>(values: &[T]) -> bool {
    for i in 0..values.len() {
        for j in 0..values.len() {
            let (left, right) = (&values[i], &values[j]);
            if (left == right) != (i == j)
                || Ord::cmp(left, right) != i.cmp(&j)
                || PartialOrd::partial_cmp(left, right) != Some(i.cmp(&j))
            {
                return false;
            }
        }
    }
    true
}

fn main() -> u8 {
    let keys = [
        Key::Escape,
        Key::Letter(7),
        Key::Letter(9),
        Key::Enter,
        Key::Function(7, false),
        Key::Function(7, true),
    ];
    if !casts() || !keeps_temporaries() {
        1
    } else if !is_ascending(&[Slope::Down, Slope::Flat, Slope::Up]) {
        2
    } else if !is_ascending(&keys) {
        3
    } else {
        0
    }
}
