// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

/// Counts the rotations that put an element in the wrong place.
fn wrong_rotations<T: PartialEq>(lens: &[usize], make: fn(usize) -> T) -> usize {
    let mut wrong = 0;
    for &len in lens {
        let shorter = [0, 1, 2, 8, 9, 32, 33, 256, 257]
            .into_iter()
            .filter(|&side| side <= len);
        for count in shorter.flat_map(|side| [side, len - side]) {
            let mut items: Vec<T> = (0..len).map(make).collect();
            items.rotate_left(count);
            wrong += (0..len).any(|at| items[at] != make((at + count) % len)) as usize;
            items.rotate_right(count);
            wrong += (0..len).any(|at| items[at] != make(at)) as usize;
        }
    }
    wrong
}

fn main() {
    // Each size of element has a limit of its own for the shorter side.
    let lens = [0, 1, 2, 3, 16, 17, 18, 66];
    println!("{}", wrong_rotations(&[0, 1, 2, 16, 17, 514], |at| (at % 251) as u8));
    println!("{}", wrong_rotations(&lens, |at| at as u16));
    println!("{}", wrong_rotations(&lens, |at| at as u64));
    println!("{}", wrong_rotations(&lens, |at| at.to_string()));
    println!("{}", wrong_rotations(&lens, |at| [at; 5]));
    println!("{}", wrong_rotations(&lens, |_| ()));
}
