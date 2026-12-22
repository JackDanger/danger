// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A set of small numbers as the bits of a slice of words.

ghost { from Rattle.bits_theory.specs.Sets use member };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from native.List use get_or };

/// How many words a set of numbers below n takes.
pub fn words_for(n: usize) -> usize
    ensures { result ≡ n / 64 + 1 }
{
    n / 64 + 1
}

pub fn has(set: &[u64], x: u32) -> bool
    requires { x / 64 < length set.now }
    ensures { result ≡ member set.now x }
{
    (set[(x / 64) as usize] >> (x % 64)) & 1 == 1
}

pub fn add(set: &mut [u64], x: u32)
    requires { x / 64 < length set.old }
    ensures {
        ((y : ℕ) → member set.new y ≡ (eqb y x || member set.old y))
        × (length set.new ≡ length set.old)
    }
{
    set[(x / 64) as usize] |= 1u64 << (x % 64);
}

pub fn remove(set: &mut [u64], x: u32)
    requires { x / 64 < length set.old }
    ensures {
        ((y : ℕ) → member set.new y ≡ (not (eqb y x) && member set.old y))
        × (length set.new ≡ length set.old)
    }
{
    set[(x / 64) as usize] &= !(1u64 << (x % 64));
}

pub fn clear(set: &mut [u64])
    ensures { (y : ℕ) → member set.new y ≡ false }
{
    for i in 0..set.len() {
        set[i] = 0;
    }
}

pub fn copy(into: &mut [u64], from: &[u64])
    requires { length into.old ≤ length from.now }
    ensures { (i : ℕ) → i < length into.old → get_or into.new i 0 ≡ get_or from.now i 0 }
{
    for i in 0..into.len() {
        into[i] = from[i];
    }
}

/// Adds `from` to `into`, and answers whether that changed it.
pub fn union(into: &mut [u64], from: &[u64]) -> bool
    requires { length into.old ≤ length from.now }
{
    let mut added = 0;
    for i in 0..into.len() {
        added |= from[i] & !into[i];
        into[i] |= from[i];
    }
    added != 0
}

/// For sets of one length.
pub fn is_subset(part: &[u64], whole: &[u64]) -> bool
    requires { length part.now ≤ length whole.now }
    ensures { T result → (y : ℕ) → T (member part.now y) → T (member whole.now y) }
{
    for i in 0..part.len() {
        if part[i] & !whole[i] != 0 {
            return false;
        }
    }
    true
}

#[derive(Drop)]
pub enum Next {
    Member { x: u32 },
    End,
}
