// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function returns a loan on one path, and uses its lender on the other.

pub fn nonempty<T: Copy>(items: &mut Vec<T>, default: T) -> &mut [T] {
    let all = items.as_mut_slice();
    if !all.is_empty() {
        return all;
    }
    items.push(default);
    items.as_mut_slice()
}

/// The iterator keeps the shorter lifetime, and is only dropped.
pub fn find_or_add(items: &mut Vec<u8>, wanted: u8) -> Option<&u8> {
    for item in items.iter() {
        if *item == wanted {
            return Some(item);
        }
    }
    items.push(wanted);
    items.last()
}

/// A `Vec` isn't elastic, so only the outer lifetime grows.
pub fn rows<'a, 'b>(table: &'a mut Vec<Vec<&'b u8>>) -> &'a [Vec<&'b u8>] {
    let all = table.as_slice();
    if !all.is_empty() {
        return all;
    }
    table.push(Vec::new());
    table.as_slice()
}

pub fn both(pair: &mut (u8, u8), is_ready: bool) -> [&u8; 2] {
    let parts = [&pair.0, &pair.1];
    if is_ready {
        return parts;
    }
    pair.0 = 1;
    [&pair.0, &pair.1]
}

/// It isn't elastic either, but this crate sees its fields.
#[derive(Clone, Copy)]
pub struct Line<'a> {
    text: &'a str,
}

fn parse(buffer: &String) -> Option<Line<'_>> {
    if buffer.is_empty() {
        None
    } else {
        Some(Line {
            text: buffer.as_str(),
        })
    }
}

pub fn next_line(buffer: &mut String) -> Line<'_> {
    loop {
        if let Some(line) = parse(buffer) {
            return line;
        }
        buffer.push_str("more");
    }
}

// In these, the arms leave a variable at different lifetimes, and nothing reads it again.

pub fn set_in_one_arm(given: &u8, local: u8, is_early: bool, is_set: bool) -> &u8 {
    let (mut chosen, mut pair) = (given, (given, 1u8));
    if is_early {
        return if is_set { chosen } else { pair.0 };
    }
    let borrowed = &local;
    if is_set {
        chosen = borrowed;
        pair.0 = borrowed;
    }
    let _read = *borrowed;
    given
}

pub fn pushed_in_one_arm(given: &u8, local: u8, is_early: bool, is_set: bool) -> Vec<&u8> {
    let mut all = vec![given];
    if is_early {
        return all;
    }
    if is_set {
        all.push(&local);
    }
    Vec::new()
}

pub fn moved_in_one_arm(given: &u8, local: u8, is_early: bool, is_set: bool) -> Vec<&u8> {
    let mut all = vec![given];
    if is_early {
        return all;
    }
    if is_set {
        all = vec![&local];
        drop(all);
    }
    Vec::new()
}
