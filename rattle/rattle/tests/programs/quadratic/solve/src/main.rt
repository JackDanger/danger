// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads `a`, `b` and `c`, and writes a root of `a x² + b x + c`. Each is an `f64`'s eight bytes, lowest first.

#![never_panics]

mod bytes;

use bytes::{read_number, write_number};

#[total]
fn is_in_range(a: f64, b: f64, c: f64) -> bool
    ensures { result ≡ specs.is_in_range a b c }
{
    let huge = 3.273390607896142e150; // 2 to the 500th.
    (a.abs() <= huge) & (b.abs() <= huge) & (c.abs() <= huge) & (a != 0.0)
}

/// Gives the exit status, unless the input ends early or a system call fails.
fn solve() -> Option<u8>
    always io { specs.Own (specs.IsSolving io.old) io.log }
    ensures io { specs.UnlessStopped result io.new (specs.Solves io.old io.new) }
{
    let a = read_number(8)?;
    let b = read_number(8)?;
    let c = read_number(8)?;

    let (a, b, c) = (f64::from_bits(a), f64::from_bits(b), f64::from_bits(c));
    if !is_in_range(a, b, c) {
        return Some(2);
    }
    let Some(x) = roots::root(a, b, c) else {
        return Some(1);
    };

    write_number(x.to_bits(), 8)?;
    Some(0)
}

#[never_panics]
fn main() -> u8
    always io { specs.Own (specs.IsSolving []) io.log }
    ensures io {
        let calls = specs.all_calls io.log in
        specs.Solves [] calls result ⊎ ((result ≡ 3) × specs.IsStopped calls)
    }
{
    let Some(status) = solve() else {
        return 3;
    };
    status
}
