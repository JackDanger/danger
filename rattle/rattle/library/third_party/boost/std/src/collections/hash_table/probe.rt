// Common base for Boost.Unordered open-addressing tables.
//
// Copyright 2022-2025 Joaquin M Lopez Munoz.
// Copyright 2023 Christian Mazakas.
// Copyright 2024 Braden Ganetsky.
// Distributed under the Boost Software License, Version 1.0.
// (See accompanying file LICENSE_1_0.txt or copy at
// http://www.boost.org/LICENSE_1_0.txt)
//
// See https://www.boost.org/libs/unordered for library home page.
// Modified by Anthropic, 2026-12-14

//! The windows of a hash, in the order that its key tries them.

use super::{EMPTY, HashTable, window};
use crate::intrinsics::{wrapping_add, wrapping_mul};
use core::marker::Model;
use core::simd::u8x16;

/// It fits in an instruction, so it takes no register in a caller's loop.
const MULTIPLIER: u64 = 0x4f1b_bcdd;

/// What a search needs of a table. It is a copy, so that it stays in registers.
#[derive(Clone, Copy)]
pub(crate) struct Windows<'a> {
    bytes: &'a [u8],
    mask: usize,
}

impl<'a> Model for Windows<'a> {
    ghost Value = { specs.table.Windows };
    ghost Windows = { λ bytes mask. record { bytes = bytes.now; mask = mask } };
}

/// How far a search has got.
#[derive(Clone, Copy)]
pub(crate) struct Probe {
    pub(crate) home: usize,
    /// The hash, but the bits that picked its first home now count the steps. So the two take one register.
    trail: u64,
    mask: usize,

    ghost is_power: { specs.table.IsPower (mask + 1) },
}

impl Model for Probe {
    ghost Value = { specs.table.Probe };
    ghost Probe = {
        λ home trail mask.
          record { home = home; salt = specs.table.salt_of mask trail; steps = trail % (mask + 1); mask = mask }
    };
}

impl HashTable {
    #[inline(always)]
    pub(crate) fn windows(&self) -> Windows<'_>
        ensures { result ≡ specs.table.windows self.now }
        ensures is_table { specs.table.IsTable self.now }
        ensures fits { 4 * self.now.mask < 2 ^ usize_bits }
    {
        Windows {
            bytes: self.block.bytes(),
            mask: self.block.mask(),
        }
    }
}

impl Windows<'_> {
    #[inline(always)]
    pub(crate) fn probe(self, hash: u64) -> Probe
        requires { specs.table.IsPower (self.mask + 1) }
        ensures { specs.table.IsProbe self.mask hash result }
        ensures steps { result.steps ≡ 0 }
    {
        let home = home(self.mask, hash);
        Probe {
            home,
            trail: hash - home as u64,
            mask: self.mask,
        }
    }

    /// The window's lanes whose keys may have the probe's hash.
    #[inline(always)]
    pub(crate) fn matches(self, probe: Probe, tags: u8x16) -> u64
        requires { specs.table.HasHome self probe.home }
        ensures {
            specs.window.AreLanes 16
              (λ lane. eqb (specs.window.byte self.bytes (probe.home + lane)) (specs.window.byte tags lane)) result
        }
    {
        window::matching(self.bytes, probe.home, tags)
    }

    #[inline(always)]
    pub(crate) fn goes_on(self, probe: Probe) -> bool
        requires { specs.table.HasHome self probe.home × (probe.mask ≡ self.mask) }
        ensures { result ≡ (specs.window.is_marked self.bytes self.mask probe.home && ltb probe.steps self.mask) }
    {
        self.mask != 0
            && window::is_marked(self.bytes, self.mask, probe.home)
            && home(probe.mask, probe.trail) < self.mask
    }

    #[inline(always)]
    pub(crate) fn advance(self, probe: Probe) -> Probe
        requires { probe.steps < self.mask × (probe.mask ≡ self.mask) }
        ensures { (hash : ℕ) → specs.table.IsProbe self.mask hash probe → specs.table.IsProbe self.mask hash result }
        ensures steps { result.steps ≡ probe.steps + 1 }
    {
        Probe {
            home: next_home(probe.mask, probe.trail, probe.home),
            trail: probe.trail + 1,
            mask: probe.mask,
        }
    }
}

/// The first empty slot of the hash's windows, as a home and a lane. It marks the homes of those that are full.
#[cold]
#[inline(never)]
pub(super) fn vacancy(bytes: &mut [u8], mask: usize, hash: u64) -> (usize, usize)
    requires { specs.table.HasVacancy bytes.old mask }
    ensures is_vacant { specs.table.IsVacancy bytes.new mask hash result.0 result.1 }
    ensures keeps { specs.window.OnlyMarks mask bytes.old bytes.new }
{
    let mut at = home(mask, hash);

    // Only the proof reads this.
    let mut steps: usize = 0;
    loop {
        let empty = window::having(bytes, at, EMPTY);
        if empty != 0 {
            return (at, window::first_lane(empty));
        }
        window::mark(bytes, mask, at);
        at = next_home(mask, hash, at);
        steps += 1;
    }
}

#[inline(always)]
pub(super) fn home(mask: usize, hash: u64) -> usize
    ensures { specs.table.IsPower (mask + 1) → result ≡ hash % (mask + 1) }
    ensures inside { result ≤ mask }
{
    (hash & mask as u64) as usize
}

/// This is `at * M + c`, where `M` is one more than a multiple of 4, and `c = salt * (M + 1) + M` is odd. So it reaches
/// every home. It scatters neighbors, since otherwise copying one table to a smaller one, in order, would pile its
/// keys up.
#[inline(always)]
fn next_home(mask: usize, hash: u64, at: usize) -> usize
    requires { specs.table.IsPower (mask + 1) }
    ensures { result ≡ specs.table.next_home mask (specs.table.salt_of mask hash) at }
    ensures inside { result ≤ mask }
{
    // The rest of the hash parts keys that have the same home.
    let rest = hash - home(mask, hash) as u64;
    let salt = wrapping_mul(rest ^ rest >> 32, MULTIPLIER) >> 32;

    let start = wrapping_add(wrapping_add(at as u64, salt), 1);
    home(mask, wrapping_add(wrapping_mul(start, MULTIPLIER), salt))
}
