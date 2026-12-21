// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions with clauses about IO.

use crate::{Counter, make, spend};

#[total]
fn quietly()
    ensures io { io.new ≡ io.old }
{}

#[total]
fn after_some(byte: u8) -> u8
    ghost count: { ℕ }
    requires io { length io.old ≡ count }
    ensures io { length io.new ≡ count }
{
    quietly();
    byte
}

#[total]
pub fn at_first<T: Drop>(item: T)
    ghost count: { ℕ }
    requires io { length io.old ≡ count + 1 }
    ensures io { length io.new ≡ count + 1 }
{
    if after_some(0) > 0 {
        quietly();
    }
}

#[total]
pub fn count_down<T>(item: &T, left: u8)
    ensures io { io.new ≡ io.old }
{
    if left > 0 {
        quietly();
        count_down(item, left - 1);
    }
}

pub fn bump(counter: &mut &mut dyn Counter)
    ensures io { io.new ≡ io.old }
{
    counter.bump();
    quietly();
}

pub fn copy_flag(flag: bool) -> bool
    ensures io { (result ≡ flag) × (io.new ≡ io.old) }
{
    let mut kept = false;
    'copy: {
        kept = flag;
    }
    quietly();
    kept
}

pub fn keep_a_ticket(mut again: bool)
    ensures io { io.new ≡ io.old }
{
    make();
    while again {
        quietly();
        again = false;
    }
    spend();
}

/// These three also have a plain contract, and a proof of each.
#[total]
#[unconfined]
pub fn to_zero(left: u8) -> u8
    ensures { result ≡ 0 }
    ensures io { io.new ≡ io.old }
{
    if left > 0 { to_zero(left - 1) } else { 0 }
}

#[unconfined]
pub fn repeat(mut left: u8)
    ensures io { io.new ≡ io.old }
{
    while left > 0 {
        left = to_zero(left);
    }
}

#[unconfined]
pub fn print(bytes: &[u8])
    requires io { 0 < length bytes.now }
    always io { specs.Own (specs.Writes 1 bytes.now io.old) io.log }
{
    let _ = std::io::write(1, bytes);
}
