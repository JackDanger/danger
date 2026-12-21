// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each pattern tests variants in place, and binds their fields after splitting the slice. None has a goal.

use core::marker::Model;

#[total]
fn both<T>(items: &mut [Option<T>]) -> Option<(&mut T, &mut T)> {
    match items {
        [Some(first), Some(second)] => Some((first, second)),
        _ => None,
    }
}

#[total]
fn from_each_end(items: &mut [Result<u8, bool>]) {
    if let [_, Ok(first), Err(second), middle @ .., Err(next_to_last), Ok(last), Ok(_)] = items {
        *first = *last;
        *next_to_last = *second;
        middle.len();
    }
}

#[total]
fn last_two(items: &mut [Option<u8>]) {
    if let [.., Some(next_to_last), Some(last)] = items {
        *last = *next_to_last;
    }
}

#[total]
fn corners(grid: &mut [[Option<u8>; 2]; 2]) {
    if let [[Some(a), Some(b)], [None, Some(d)]] = grid {
        *d = *a ^ *b;
    }
}

#[total]
fn ends_of_array(items: &mut [Option<u8>; 5]) {
    match items {
        [Some(first), .., Some(inner), Some(last)] => *last = *first ^ *inner,
        [first, .., Some(inner), _] => *first = Some(*inner),
        _ => {}
    }
}

#[total]
fn in_rows(rows: &mut [&mut [Option<u8>]]) {
    if let [[Some(a), .., Some(b)], .., [Some(c), .., Some(d)]] = rows {
        *a = *d;
        *c = *b;
    }
}

#[total]
fn nested(items: &mut [(Option<Option<u8>>, Option<u8>)]) {
    if let [(Some(Some(a)), Some(b)), (Some(Some(c)), _), ..] = items {
        *a = *b ^ *c;
    }
}

/// The second arm is bound in several places, one of which has tested a variant.
#[total]
fn by_several_ways(items: &mut [Option<bool>]) -> usize {
    match items {
        [Some(true), _, ..] | [] => 0,
        [_, rest @ ..] => rest.len(),
    }
}

/// Its value doesn't say which variant it is.
enum Side {
    Left(u8),
    Right(u8),
}

impl Model for Side {
    ghost Value = { ℕ };
    ghost Left = { λ it. it };
    ghost Right = { λ it. it };
}

#[total]
fn modeled(sides: &mut [Side]) {
    if let [Side::Left(left), Side::Right(right)] = sides {
        *left = *right;
    }
}
