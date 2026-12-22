// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::ops::RangeInclusive;

fn spent(first: usize, last: usize) -> RangeInclusive<usize> {
    let mut range = first..=last;
    while range.next().is_some() {}
    range
}

fn main() {
    let mut items = [0, 1, 2, 3];

    // Every pair of ranges, of each kind, with ends up to one past the length.
    for code in 0..6 * 6 * 6 * 6 {
        let (a, b, c, d) = (code % 6, code / 6 % 6, code / 36 % 6, code / 216);
        let letter = |outcome: Result<[&mut [u8]; 2], _>| match outcome {
            Ok([one, other]) => (b'a' + one.iter().sum::<u8>() * 3 + other.len() as u8) as char,
            Err(std::slice::GetDisjointMutError::IndexOutOfBounds) => '-',
            Err(std::slice::GetDisjointMutError::OverlappingIndices) => '+',
        };
        print!("{}", letter(items.get_disjoint_mut([a..b, c..d])));
        print!("{}", letter(items.get_disjoint_mut([a..=b, c..=d])));
        print!("{}", letter(items.get_disjoint_mut([spent(a, b), c..=d])));
        if code % 36 == 35 {
            println!();
        }
    }

    let mut words = vec!["a".to_string(), "b".to_string(), "c".to_string(), "d".to_string(), "e".to_string()];
    if let Ok([middle, none, end, start, also_none]) = words.get_disjoint_mut([1..3, 3..3, 3..5, 0..1, 3..3]) {
        middle.swap_with_slice(end);
        start[0].push('!');
        println!("{} {}", none.len(), also_none.len());
    }
    if let Ok([last, first, rest]) = words.get_disjoint_mut([4..=4, 0..=0, 1..=3]) {
        std::mem::swap(&mut last[0], &mut first[0]);
        rest.reverse();
    }
    if let Ok([third, first, second]) = words.get_disjoint_mut([2, 0, 1]) {
        std::mem::swap(third, first);
        second.clear();
    }
    println!("{words:?}");

    println!("{:?}", items.get_disjoint_mut([0..1, 0..1, 0..9]));
    println!("{:?}", items.get_disjoint_mut([0..9, 0..1, 0..1]));
    println!("{:?}", items.get_disjoint_mut([0..=usize::MAX]));
    println!("{:?}", items.get_disjoint_mut([usize::MAX, 0]));
    println!("{:?}", items.get_disjoint_mut::<usize, 0>([]));
    println!("{:?}", [(); 3].get_disjoint_mut([2..3, 0..2]));
    println!("{:?}", [0u8; 0].get_disjoint_mut([0..0, 0..0]));
}
