// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value comes with what its type says, and a measure sees everything that isn't lent.

// Lengths

fn fill(all: &mut [u8]) {}

fn third(all: &[u8]) -> u8
    requires { length all.now ≡ 4 }
{
    all[2]
}

pub fn of_an_argument(all: &[u8; 4]) -> u8 {
    third(all)
}

pub fn after_a_loan() -> u8 {
    let mut buffer = [0u8; 4];
    fill(&mut buffer);
    third(&buffer)
}

pub fn of_a_lent_slice(all: &mut [u8], is_filled: bool) -> u8
    requires { length all.old ≡ 4 }
{
    let lent = &mut *all;
    if is_filled {
        fill(lent);
    }
    fill(lent);
    third(all)
}

pub fn lent_on_one_way(all: &mut [u8], other: &mut [u8], is_chosen: bool) -> u8
    requires { length all.old ≡ 4 }
{
    let lent = if is_chosen { &mut *all } else { &mut *other };
    fill(lent);
    third(all)
}

// Invariants

#[derive(Drop)]
pub struct Twins {
    left: u8,
    right: u8,
    ghost same: { left ≡ right },
}

fn compare(twins: &Twins)
    requires { twins.now.left ≡ twins.now.right }
{
}

fn touch(twins: &mut Twins) {}

pub fn passed_on(twins: Twins) -> Twins
    ensures { result.left ≡ result.right }
{
    twins
}

pub fn in_a_variant(maybe: &mut Option<Twins>) {
    if let Some(twins) = maybe {
        compare(twins);
        touch(twins);
        compare(twins);
    }
}

// Numbers

fn any_limit() -> usize {
    3
}

pub fn moving_limit() {
    let mut limit = any_limit();
    let mut count = 0;
    while count < limit {
        count += 1;
        limit = any_limit();
    }
}

// Measures

#[total]
pub fn each_index(items: &[u32]) {
    let mut index = 0;
    while index < items.len() {
        index += 1;
    }
}

#[total]
pub fn next_index<const N: usize>(index: usize) -> usize
    requires { index < N }
{
    index + 1
}

pub struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

#[total]
pub fn skip_to(cursor: &mut Cursor<'_>, end: usize) {
    let last = end;
    while cursor.at < last {
        cursor.at += 1;
    }
}

fn backwards(items: &[u8]) -> u8 {
    let (mut index, mut sum) = (items.len(), 0);
    while index > 0 {
        index -= 1;
        sum ^= items[index];
    }
    sum
}

/// It would overflow with 32 bits, but its literal rules those targets out.
fn in_sectors(count: usize) -> usize {
    if count < 0x10_0000_0000 { count * 512 } else { 0 }
}

#[derive(Clone, Copy)]
struct Point {
    x: u8,
    y: u8,
}

/// The branch's value is named after `point`, so the join has two ranges for `point-x`.
fn named_alike(mut point: Point, is_reset: bool) -> u8 {
    point = if is_reset {
        Point { x: 0, y: 0 }
    } else {
        point.x = 1;
        point
    };
    if point.y == 0 { point.x } else { 1 }
}

fn lowered(mut rank: u8) -> u8
    requires { rank ≤ this-call.lock_limit }
    ensures { result ≤ this-call.lock_limit }
{
    while rank > 9 {
        rank -= 1;
    }
    rank
}
