// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn pick(items: &[Option<u8>]) -> u8 {
    match items {
        [] | [None, ..] => 0,
        [Some(first), Some(1)] => *first + 10,
        [Some(first), ..] => *first,
    }
}

/// This covers a slice of one only because its first element is its last.
fn ends(bits: &[bool]) -> u8 {
    match bits {
        [] => 0,
        [false, ..] => 1,
        [.., true] => 2,
        [true, .., false] => 3,
    }
}

fn guarded(items: &[u8]) -> usize {
    match *items {
        [first, .., last] if first > last => 9,
        [_, ref middle @ .., _] if middle.len() > 1 => middle.len(),
        [.., last] => last as usize,
        [] => 0,
    }
}

fn lends_apart(items: &mut [u8]) {
    if let [_, ref mut low, step, ref mut middle @ .., ref mut high, _] = *items {
        middle[0] = *low + *high;
        *low += step;
        *high += step;
    }
}

fn swaps_last(pairs: &mut [(u8, u8)]) {
    if let [.., (left, right)] = pairs {
        std::mem::swap(left, right);
    }
}

fn is_pair(items: &[u8]) -> bool {
    let test = || matches!(items, [_, _]);
    test()
}

fn around_nothing(mut pair: [u8; 2]) -> u8 {
    let [first, _none @ .., last] = &mut pair;
    *last += *first;
    let [_, _none @ .., sum] = pair;
    sum
}

pub fn run() {
    println!("{}", around_nothing([1, 2]));
    println!("{} {} {}", pick(&[None]), pick(&[Some(2), Some(1)]), pick(&[Some(2), Some(1), None]));
    println!("{} {} {}", ends(&[false]), ends(&[true]), ends(&[true, false]));
    println!("{} {} {}", guarded(&[2, 1]), guarded(&[1, 2, 3, 4]), guarded(&[1, 2, 3]));

    let mut items = [1, 2, 3, 4, 5, 6];
    lends_apart(&mut items);
    println!("{} {} {}", items[1], items[3], items[4]);

    let mut pairs = [(1, 2), (3, 4)];
    swaps_last(&mut pairs);
    println!("{} {} {}", pairs[0].0, pairs[1].0, is_pair(&[1, 2]));
}
