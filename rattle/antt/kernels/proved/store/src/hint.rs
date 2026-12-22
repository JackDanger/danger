// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Safe code of which the proof assumes nothing: whatever it answers is checked, or only costs time.

use super::raw::{self, Arena, T};
use std::collections::hash_map::{Entry, HashMap};
use std::hash::{BuildHasher, BuildHasherDefault, Hasher, RandomState};

#[inline(always)]
fn mix(h: u64, w: u64) -> u64 {
    h.wrapping_mul(0x9E37_79B9_7F4A_7C15)
        .wrapping_add(w.rotate_right(16))
}

#[inline(always)]
fn end(h: u64) -> u64 {
    // (the fraction of π)
    let p = (h as u128).wrapping_mul(0x243F_6A88_85A3_08D3);
    (p as u64 ^ (p >> 64) as u64) & !0xffff_ffff
}

/// A hash in the high half, and in the low half the table: one for each stretch of the heap in which the youngest kid lies, so
/// that the tables in use are small.
#[inline(always)]
pub fn node_key(age: usize, tag: u8, aux: u64, kids: &[T]) -> u64 {
    end(kids.iter().fold(aux.rotate_left(8) ^ tag as u64, |h, &k| {
        mix(h, raw::word(k))
    })) | (age >> 20) as u64
}

#[inline(always)]
pub fn row_key(kind: u8, cx: T, a: T, b: T, c: T) -> u64 {
    end([c, b, cx, a]
        .iter()
        .fold(kind as u64, |h, &k| mix(h, raw::word(k))))
}

#[inline(always)]
pub fn near_key(cx: T, a: T) -> usize {
    ((raw::word(a) ^ raw::word(cx) << 7).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        >> (64 - super::NEAR.ilog2())) as usize
}

#[inline(always)]
pub fn youngest(a: &Arena, kids: &[T]) -> T {
    match raw::sign(a) {
        0 => last(kids, |k| raw::owns(a, k)),
        sign => last(kids, |k| raw::word(k) & sign != 0),
    }
}

#[inline(always)]
fn last(kids: &[T], own: impl Fn(T) -> bool) -> T {
    kids.iter().fold(raw::leaf(0, 0, 0), |best, &k| {
        std::hint::select_unpredictable(own(k) & (raw::word(k) > raw::word(best)), k, best)
    })
}

/// From keys to numbers above 0.
#[derive(Default)]
pub struct Index {
    first: Table,
    more: Vec<Table>,
}

/// By hash. Where that is taken, by the next one that is free.
type Table = HashMap<u32, u32, BuildHasherDefault<Twice>>;

#[derive(Default)]
struct Twice(u64);

impl Hasher for Twice {
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    #[inline(always)]
    fn write_u32(&mut self, hash: u32) {
        self.0 = u64::from(hash) * 0x1_0000_0001
    }
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
}

/// So many fit in a table as it is first made.
const ROOM: usize = 1792;

/// The number that was added under a like key, after `skip` others; else 0.
#[inline(always)]
pub fn find(x: &Index, key: u64, skip: usize) -> usize {
    let table = match key as u32 as usize {
        0 => &x.first,
        k if k <= x.more.len() => &x.more[k - 1],
        _ => return 0,
    };
    table
        .get(&((key >> 32) as u32).wrapping_add(skip as u32))
        .map_or(0, |&n| n as usize)
}

#[inline(always)]
pub fn add(x: &mut Index, key: u64, n: usize) {
    let k = key as u32 as usize;
    if k > x.more.len() {
        x.more.resize_with(k, Table::default);
    }
    let table = if k == 0 {
        &mut x.first
    } else {
        &mut x.more[k - 1]
    };
    if table.capacity() == 0 {
        table.reserve(ROOM);
    }
    let mut hash = (key >> 32) as u32;
    loop {
        if let Entry::Vacant(free) = table.entry(hash) {
            free.insert(n as u32);
            // (the caller's vector is about to double, and a failed allocation would abort)
            if n >= 1 << 16 && n.is_power_of_two() {
                want_room(128 * n);
            }
            return;
        }
        hash = hash.wrapping_add(1);
    }
}

pub fn clear(x: &mut Index) {
    x.more.clear();
    x.first.clear();
    x.first.shrink_to(ROOM);
}

pub struct Spare {
    vectors: Vec<Vec<T>>,
    celled: [bool; 256],
}

impl Spare {
    pub fn new(celled: u128) -> Spare {
        Spare {
            vectors: Vec::new(),
            celled: std::array::from_fn(|t| t < 128 && celled >> t & 1 == 1),
        }
    }
}

#[inline(always)]
pub fn celled(s: &Spare, tag: u8) -> bool {
    s.celled[tag as usize]
}

#[inline(always)]
pub fn take(s: &mut Spare) -> Vec<T> {
    let mut v = s.vectors.pop().unwrap_or_else(|| Vec::with_capacity(2));
    v.clear();
    v
}

#[inline(always)]
pub fn give(s: &mut Spare, v: Vec<T>) {
    if s.vectors.len() < 1 << 12 {
        s.vectors.push(v)
    }
}

/// A node's weight, from the sum of its kids'.
#[inline(always)]
pub fn weight(tag: u8, sum: u64) -> u8 {
    if matches!(tag, super::FVAR | super::CLO | super::WCLO) {
        1
    } else {
        sum.min(254) as u8 + 1
    }
}

/// What the store unwinds with when the process is out of address space.
pub struct NoRoom;

#[cold]
pub fn no_room() -> ! {
    std::panic::resume_unwind(Box::new(NoRoom))
}

/// The bytes that `ulimit -v` and `ulimit -d` still allow, if either is set.
fn room() -> Option<usize> {
    if cfg!(miri) {
        return None;
    }
    let number = |file: &str, name: &str| -> Option<usize> {
        std::fs::read_to_string(file)
            .ok()?
            .lines()
            .find_map(|l| l.strip_prefix(name))?
            .split_whitespace()
            .next()?
            .parse()
            .ok()
    };
    let left = |(most, taken)| {
        Some(
            number("/proc/self/limits", most)?
                .saturating_sub(number("/proc/self/status", taken)? << 10),
        )
    };
    [
        ("Max address space", "VmSize:"),
        ("Max data size", "VmData:"),
    ]
    .into_iter()
    .filter_map(left)
    .min()
}

#[cold]
pub fn want_room(bytes: usize) {
    if room().is_some_and(|left| left < bytes) {
        no_room()
    }
}

/// Where to map a heap of at most so many bytes (0: anywhere), and how much of it, the best first.
/// Under `ulimit` it begins small, far from other mappings.
pub fn places(bytes: usize) -> impl Iterator<Item = (usize, usize)> {
    const FIRST: usize = 1 << 21;
    let (left, dice) = (
        if bytes > FIRST { room() } else { None },
        RandomState::new(),
    );
    // (128 GiB apart, and closer as the tries fail)
    let far = move |k: usize| {
        (
            1 << 45 | dice.hash_one(k) as usize >> 19 & usize::MAX << (37 - k / 16),
            FIRST,
        )
    };
    let whole = left.map_or(bytes, |left| bytes.min(left / 16));
    let sizes = std::iter::successors(Some(whole), |&size| (size >= 1 << 22).then_some(size / 4));
    (0..left.map_or(0, |_| 128))
        .map(far)
        .chain(sizes.map(|size| (0, size)))
}
