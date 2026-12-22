// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn touch(_: &mut [u8]) {}

#[partial]
fn lent_anew(all: &mut [u8], again: bool)
    ensures { length all.new ≡ length all.old }
{
    let mut part = &mut *all;
    while again {
        touch(part);
        part = &mut *all;
    }
    touch(part);
}

fn lent_on_one_path(all: &mut [u8], again: bool) -> usize
    ensures { result ≡ length all.old }
{
    let mut part = &mut *all;
    if again {
        touch(part);
        part = &mut *all;
    }
    touch(part);
    all.len()
}

/// `part` is in memory, so the other path and the loop have it too, with no value and no length.
#[partial]
fn set_on_one_path<'a>(mut all: &'a mut [u8], other: &'a mut [u8], again: bool) {
    let part;
    if again {
        part = other;
        let _address = &part;
        all = part;
    }
    while again {
        touch(all);
    }
}

fn passed_on(all: &mut [u8])
    ensures { length all.new ≡ length all.old }
{
    touch(all);
}

fn written_and_lent(all: &mut [u8]) {
    let (mut index, count) = (0, all.len());
    while index < count {
        if index == 0 {
            touch(all);
        } else {
            all[index] = 0;
        }
        index += 1;
    }
}

fn back_on_one_way(first: &mut [u8], second: &mut [u8], again: bool) -> usize
    ensures { result ≡ length first.old }
{
    while again {
        let mut part = &mut *first;
        if part.len() == 0 {
            first.len();
            part = &mut *second;
        }
        touch(part);
    }
    first.len()
}

fn either<'a>(_: &'a mut [u8], one: &'a mut u8) -> &'a mut u8 {
    one
}

fn back_in_a_loop(all: &mut [u8], one: &mut u8, other: &mut u8, again: bool) {
    let mut chosen = either(all, one);
    while again {
        chosen = &mut *other;
    }
    *chosen = 1;
}

/// The loop needs no invariant, since neither it nor the branch changes the last value.
fn touched(all: &mut [u8], again: bool) -> &mut [u8]
    ensures { result.new ≡ all.new }
{
    while again {
        if again {
            touch(all);
        }
    }
    all
}

// A loan that reaches the caller keeps its length too.

fn front(all: &mut [u8], count: usize) -> &mut [u8]
    requires { count ≤ length all.old }
    ensures { length result.new ≡ length result.old }
{
    all.split_at_mut(count).0
}

#[derive(Drop)]
struct Cursor<'a> {
    bytes: &'a mut [u8],
    at: usize,
    ghost inside: { at ≤ length bytes.old },
}

fn rest<'a>(cursor: &'a mut Cursor<'_>) -> &'a mut [u8] {
    cursor.bytes.split_at_mut(cursor.at).1
}

fn marked(cursor: Cursor<'_>) -> Cursor<'_>
    requires { cursor.at < length cursor.bytes.old }
    ensures { result.bytes.new ≡ cursor.bytes.new }
{
    cursor.bytes[cursor.at] = 1;
    cursor
}
