// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparing and hashing paths. They are compared by a key, which `specs/System/Path/Key.antt` explains.
//! The key is never built.

use core::cmp::Ordering;
use core::hash::Hasher;
use crate::path::components::{first_piece, is_skipped, leading_len};

/// Equal paths are usually spelled alike.
#[inline]
pub(super) fn are_equal(left: &[u8], right: &[u8]) -> bool
    ensures { result ≡ specs.cmp.is_eq (specs.path.order left.now right.now) }
{
    left == right || order(left, right).is_eq()
}

pub(super) fn order(left: &[u8], right: &[u8]) -> Ordering
    ensures { result ≡ specs.path.order left.now right.now }
{
    // A rank depends on the two bytes after its own.
    let shared = shared_prefix(left, right);
    let start = if shared < 2 { 0 } else { shared - 2 };

    let (mut in_left, mut in_right) = (start, start);
    loop {
        let (one, other) = (next_rank(left, in_left), next_rank(right, in_right));
        let Some((one, after_one)) = one else {
            return if other.is_none() { Ordering::Equal } else { Ordering::Less };
        };
        let Some((other, after_other)) = other else {
            return Ordering::Greater;
        };
        if one != other {
            return if one < other { Ordering::Less } else { Ordering::Greater };
        }
        in_left = after_one;
        in_right = after_other;
    }
}

pub(super) fn hash<H: Hasher>(path: &[u8], state: &mut H)
    ensures { H-Hasher.state state.new ≡ specs.path.hash path.now (H-Hasher.state state.old) }
{
    let (lead, mut rest) = path.split_at(leading_len(path, true));
    if !lead.is_empty() {
        hash_component(lead, state);
    }
    while let Some((piece, after)) = first_piece(rest) {
        if !is_skipped(piece) {
            hash_component(piece, state);
        }
        rest = after;
    }
    state.write_u16(b'/' as u16);
}

#[inline]
fn hash_component<H: Hasher>(text: &[u8], state: &mut H)
    ensures { H-Hasher.state state.new ≡ specs.path.hash_component text.now (H-Hasher.state state.old) }
{
    state.write(text);
    state.write_u8(b'/');
}

fn shared_prefix(left: &[u8], right: &[u8]) -> usize
    ensures inside { result ≤ length left.now × result ≤ length right.now }
    ensures agree { (i : ℕ) → i < result → specs.parts.byte_at left.now i ≡ specs.parts.byte_at right.now i }
{
    let len = if left.len() < right.len() { left.len() } else { right.len() };
    let mut index = 0;
    while index < len && left[index] == right[index] {
        index += 1;
    }
    index
}

/// The first rank from `start` on, and the index after its byte.
#[inline]
fn next_rank(path: &[u8], start: usize) -> Option<(u16, usize)>
    requires { start ≤ length path.now }
    ensures { specs.path_key.IsNext path.now start result }
{
    let mut index = start;
    while index < path.len() {
        if let Some(rank) = rank(path, index) {
            return Some((rank, index + 1));
        }
        index += 1;
    }
    None
}

#[inline]
fn rank(path: &[u8], index: usize) -> Option<u16>
    requires { index < length path.now }
    ensures { result ≡ specs.path_key.rank path.now index }
{
    let (byte, len) = (byte_at(path, index), path.len());
    if byte == b'/' {
        return if index == 0 { Some(0) } else { None };
    }
    if index != 0 && byte_at(path, index - 1) != b'/' {
        return Some(259 + byte as u16);
    }
    if byte == b'.' {
        let next = byte_at(path, index + 1);
        if next == b'/' {
            return if index == 0 { Some(1) } else { None };
        }
        if next == b'.' && index + 1 < len && byte_at(path, index + 2) == b'/' {
            return Some(2);
        }
    }
    Some(3 + byte as u16)
}

#[inline]
fn byte_at(path: &[u8], index: usize) -> u8
    ensures is { result ≡ specs.parts.byte_at path.now index }
    ensures past_the_end { length path.now ≤ index → result ≡ 47 }
{
    if index < path.len() { path[index] } else { b'/' }
}
