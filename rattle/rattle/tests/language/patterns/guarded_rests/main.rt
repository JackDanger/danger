// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A guard sees the rest of an array, which is bound only once the guard holds.

struct Noisy(u8);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

fn copied(array: [u8; 4]) -> u8 {
    match array {
        [first, rest @ ..] if first == rest[2] => rest[0],
        [rest @ .., 7..=9] if rest.len() == 3 && rest[0] > 4 => rest[2],
        [first, middle @ .., last] if middle == [first, last] => 100,
        [_, _, _, _, none @ ..] if none.len() > 0 => 101,
        [all @ ..] if all[1] == 0 => 102,
        _ => 0,
    }
}

fn moved(array: [Noisy; 3]) {
    match array {
        [first, rest @ ..] if rest[0].0 == 0 => println!("front {} {}", first.0, rest[1].0),
        [rest @ .., _] if rest[1].0 == 5 => println!("back {}", rest[0].0),
        _ => println!("neither"),
    }
    println!("end");
}

fn lent(array: &mut [u8; 3]) {
    match array {
        [first, rest @ ..] if rest[0] > *first => rest[1] = *first,
        [rest @ .., last] if rest[0] == *last => *rest = [0, 0],
        _ => {}
    }
}

fn nested(value: Option<[(u8, u8); 2]>, other: bool) -> u8 {
    match value {
        Some([(a, _), rest @ ..] | [rest @ .., (_, a)]) if rest[0].0 == a => a,
        Some([_, ref rest @ ..]) if other => rest[0].1,
        _ => 0,
    }
}

fn main() {
    for array in [
        [1, 2, 3, 1],
        [5, 1, 2, 8],
        [1, 1, 2, 2],
        [1, 0, 2, 3],
        [1, 2, 3, 4],
        [4, 3, 2, 8],
    ] {
        println!("{}", copied(array));
    }

    for middle in [0, 5] {
        moved([Noisy(1), Noisy(middle), Noisy(3)]);
    }

    for mut array in [[1, 2, 3], [3, 2, 3], [3, 2, 1]] {
        lent(&mut array);
        println!("{array:?}");
    }

    println!("{}", nested(Some([(1, 2), (1, 4)]), false));
    println!("{}", nested(Some([(4, 2), (1, 4)]), false));
    println!("{}", nested(Some([(5, 2), (1, 4)]), true));
    println!("{}", nested(None, true));
}
