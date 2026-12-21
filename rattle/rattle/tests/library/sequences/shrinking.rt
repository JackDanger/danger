// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::ops::Bound::{self, Excluded, Included, Unbounded};

fn shared() {
    let all = [1, 2, 3, 4, 5, 6];
    let mut rest = &all[..];
    println!("{:?} {:?}", rest.split_off(..2), rest);
    println!("{:?} {:?}", rest.split_off(3..), rest);
    println!("{:?} {:?}", rest.split_off(..=3), rest);
    println!("{:?} {:?}", rest.split_off(4..), rest);
    println!("{:?} {:?}", rest.split_off(..=usize::MAX), rest);
    println!("{:?} {:?} {:?}", rest.split_off_first(), rest.split_off_last(), rest);
    println!("{:?} {:?}", rest.split_off(..=0), rest);
    println!("{:?} {:?} {:?}", rest.split_off_first(), rest.split_off_last(), rest.split_off(..0));
}

fn unique() {
    let mut all = [1, 2, 3, 4, 5, 6, 7];
    let mut rest = &mut all[..];
    rest.split_off_mut(..2).unwrap()[1] = 20;
    rest.split_off_mut(4..).unwrap()[0] = 70;
    println!("{:?} {:?}", rest.split_off_mut(5..), rest.split_off_mut(..=4));
    *rest.split_off_first_mut().unwrap() = 30;
    *rest.split_off_last_mut().unwrap() = 60;
    rest.split_off_mut(..=1).unwrap().reverse();
    println!("{:?} {:?}", rest.split_off_first_mut(), rest.split_off_last_mut());
    println!("{all:?}");
}

fn bounds() {
    let mut all = [1, 2, 3];
    let ends = |at: usize| -> [Bound<usize>; 2] { [Included(at), Excluded(at)] };
    let mut each = vec![Unbounded];
    for at in [0, 1, 2, 3, 4, usize::MAX] {
        each.extend(ends(at));
    }
    for start in &each {
        for end in &each {
            let shared = all.get((*start, *end)).map(|part| part.to_vec());
            assert_eq!(all.get_mut((*start, *end)).map(|part| part.to_vec()), shared);
            print!("{shared:?} ");
        }
        println!();
    }
    all[(Excluded(0), Unbounded)][0] = 9;
    println!("{:?}", &all[(Included(1), Included(2))]);
}

fn places() {
    let mut all = [1u32, 2, 3, 4];
    let range = all.as_ptr_range();
    println!("{} {}", range.end.addr() - range.start.addr(), range.start == all.as_ptr());
    let range = all[1..].as_mut_ptr_range();
    println!("{}", range.end.addr() - range.start.addr());
    let other = 2;
    println!("{:?} {:?} {:?}", all.element_offset(&all[2]), all[1..].element_offset(&all[0]), all.element_offset(&other));
    let pairs = [[1u8, 2], [3, 4]];
    let between = pairs.as_flattened()[1..3].as_array::<2>().unwrap();
    println!("{:?} {:?}", pairs.element_offset(between), pairs.element_offset(&pairs[1]));

    let mut windows = all.array_windows::<2>();
    println!("{} {:?} {:?} {:?}", windows.len(), windows.next(), windows.next_back(), windows.size_hint());
    println!("{:?}", all.array_windows().map(|[a, b, c]| a + b * c).collect::<Vec<_>>());
    println!("{:?}", all.array_windows::<5>().next());
}

fn conversions() {
    let (a, b, c): (String, String, String) = ["a", "b", "c"].map(String::from).into();
    let back: [String; 3] = (c, b, a).into();
    let one: (u8,) = [7].into();
    let twelve: [u8; 12] = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12).into();
    println!("{back:?} {one:?} {twelve:?}");

    let (mut some, mut none) = (Some(5), None::<u8>);
    some.as_mut_slice()[0] += 1;
    println!("{:?} {:?}", some.as_slice(), none.as_slice());
    println!("{:?}", none.as_mut_slice());
}

fn main() {
    shared();
    unique();
    bounds();
    places();
    conversions();
}
