// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Swapping two elements of a slice, which may be the same one, at each size of element.

#![dialect(Rust)]

fn every_pair<T: Clone + PartialEq>(items: &[T]) -> usize {
    let mut right = 0;
    for one in 0..items.len() {
        for other in 0..items.len() {
            let mut swapped = items.to_vec();
            swapped.swap(one, other);
            let mut wanted = items.to_vec();
            wanted[one] = items[other].clone();
            wanted[other] = items[one].clone();
            right += (swapped == wanted) as usize;
        }
    }
    right
}

fn main() {
    println!("{}", every_pair(&[1u8, 2, 3, 4, 5]));
    println!("{}", every_pair(&[(), (), ()]));
    println!("{}", every_pair(&[String::from("a"), String::from("bc"), String::new()]));
    println!("{}", every_pair(&[[1u8; 128], [2; 128], [3; 128]]));
    println!("{}", every_pair(&[[1u8; 129], [2; 129], [3; 129]]));
    println!("{}", every_pair(&[[1u64; 1000], [2; 1000], [3; 1000], [4; 1000]]));
}
