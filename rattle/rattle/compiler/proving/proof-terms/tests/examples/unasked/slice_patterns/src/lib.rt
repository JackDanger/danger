// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! None of these has a goal, though none may panic.

#[total]
fn first(bytes: &[u8]) -> u8 {
    match bytes {
        [] => 0,
        [byte, ..] => *byte,
    }
}

#[total]
fn ends<T>(items: &[T]) -> Option<(&T, &[T], &T, &T)> {
    let [first, middle @ .., next_to_last, last] = items else {
        return None;
    };
    Some((first, middle, next_to_last, last))
}

/// The last arm is reached by ruling out each shorter length, and not in order.
#[total]
fn by_length(bytes: &[u8]) -> u8 {
    match bytes {
        [_, second] => *second,
        [] => 0,
        [only] => *only,
        [_, _, third, ..] => *third,
    }
}

/// The second arm is reached at several lengths.
#[total]
fn after_join(bytes: &[u8]) -> &[u8] {
    match bytes {
        [0] | [0, 0] => bytes,
        [_, rest @ ..] => rest,
        [] => bytes,
    }
}

#[total]
fn guarded(bytes: &mut [u8]) {
    match bytes {
        [first, .., last] if *first < *last => *first = *last,
        [.., last] => *last = 0,
        [] => {}
    }
}

#[total]
fn last_found(found: &[Option<u8>]) -> u8 {
    match found {
        [.., Some(byte)] | [.., Some(byte), None] => *byte,
        _ => 0,
    }
}

/// The alternatives disagree on the variant of only their own element.
#[total]
fn beside_alternatives(found: &[Option<u8>]) -> u8 {
    match found {
        [Some(byte), None | Some(0)] => *byte,
        _ => 0,
    }
}

#[total]
fn lend_one_of_array(mut bytes: [u8; 2]) -> [u8; 2] {
    let [ref mut first, second] = bytes;
    *first = second;
    bytes
}

#[total]
fn corners(rows: &[&[u8]]) -> (u8, u8) {
    match rows {
        [[first, ..], .., [.., last]] => (*first, *last),
        _ => (0, 0),
    }
}

#[total]
fn of_both(left: &[u8], right: Option<&[u8]>) -> u8 {
    match (left, right) {
        ([], Some([.., byte])) => *byte,
        ([byte, ..], _) => *byte,
        _ => 0,
    }
}

#[total]
fn last_mut<T>(items: &mut [T]) -> Option<&mut T> {
    if let [.., last] = items { Some(last) } else { None }
}

#[total]
fn lend_all<T>(items: &mut [T]) -> Option<(&mut T, &mut T, &mut [T], &mut T)> {
    let [first, second, middle @ .., last] = items else {
        return None;
    };
    Some((first, second, middle, last))
}

#[total]
fn lend_some(bytes: &mut [u8]) {
    if let [_, second, _, fourth, .., next_to_last, _] = bytes {
        (*second, *fourth, *next_to_last) = (*fourth, *next_to_last, *second);
    }
}

#[total]
fn lend_array(byte: u8) -> [u8; 3] {
    let mut bytes = [1, byte, 3];
    let [first, second, third] = &mut bytes;
    (*first, *second, *third) = (*second, *third, *first);
    bytes
}

#[total]
fn lend_tested(bytes: &mut [u8]) {
    if let [low @ 0..=9, 0, high @ 10.., .., last @ 1..] = bytes {
        (*low, *high, *last) = (*high, *last, *low);
    }
}

#[total]
fn lend_corners(rows: &mut [&mut [u8]]) {
    if let [[first, second, ..], .., [.., last]] = rows {
        (*first, *second, *last) = (*second, *last, *first);
    }
}

fn swap_pairs(mut bytes: &mut [u8]) {
    while let [first, second, rest @ ..] = bytes {
        (*first, *second) = (*second, *first);
        bytes = rest;
    }
}
