// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Invariants that name what the code can't, or what it no longer uses.

/// The invariant has `for-counter` and `for-end`.
pub fn doubled(count: u32) -> u64
    ensures { result ≡ 2 * count }
{
    let mut total = 0u64;
    for _ in 0..count {
        total += 2;
    }
    total
}

/// A label names them instead.
pub fn widely(count: u128) -> u128
    ensures { result ≡ count }
{
    let mut total = 0u128;
    'turns: for _ in 0..count {
        total += 1;
    }
    total
}

/// Nothing uses `half` after the first line that reads it.
pub fn halved(count: u32) -> u32
    ensures { result ≡ count / 2 }
{
    let half = count / 2;
    let (mut left, mut done) = (half, 0u32);
    while left > 0 {
        left -= 1;
        done += 1;
    }
    done
}

/// `chosen`'s lifetime ends before the loop, and a join comes between them.
pub fn larger(first: u32, second: u32, is_slow: bool) -> u32
    ensures { first ≤ result × second ≤ result }
{
    let chosen = if first < second { &second } else { &first };
    let (mut left, mut done) = (0u32, 0u32);
    if is_slow {
        left = *chosen;
    } else {
        done = *chosen;
    }
    while left > 0 {
        left -= 1;
        done += 1;
    }
    done
}

/// In the inner loop `row` is this turn's, as in the code, and not the counter that is one ahead.
pub fn last_row(rows: u32) -> u32
    requires { 0 < rows }
    ensures { result + 1 ≡ rows }
{
    let mut done = 0u32;
    for row in 0..rows {
        let mut left = row;
        done = 0;
        while left > 0 {
            left -= 1;
            done += 1;
        }
    }
    done
}

async fn pause() {}

pub async fn slowly(count: u32) -> u32
    ensures { result ≡ count / 2 }
{
    let (half, mut total) = (count / 2, 0u32);
    for _ in 0..half {
        pause().await;
        total += 1;
    }
    total
}
