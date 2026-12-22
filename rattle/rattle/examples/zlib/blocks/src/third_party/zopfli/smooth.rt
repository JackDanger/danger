// Copyright 2011 Google Inc. All Rights Reserved.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
// Author: lode.vandevenne@gmail.com (Lode Vandevenne)
// Author: jyrki.alakuijala@gmail.com (Jyrki Alakuijala)
// Modified by Anthropic, 2026-12-13

//! Counts whose lengths take few bits in a header.

use crate::tokens::{ALL, NEAR};

/// About what the four counts from `at` on are.
fn level_at(counts: &[u32], at: usize) -> u32
    requires { at ≤ length counts.now }
{
    if counts.len() - at >= 4 {
        let sum = counts[at]
            .wrapping_add(counts[at + 1])
            .wrapping_add(counts[at + 2]);
        sum.wrapping_add(counts[at + 3]).wrapping_add(2) / 4
    } else if at < counts.len() {
        counts[at]
    } else {
        0
    }
}

/// Makes the counts from `from` to `to` equal, if they are enough. Their sum is given.
fn level_out(counts: &mut [u32], from: usize, to: usize, sum: u32)
    requires { (from ≤ to) × (to ≤ length counts.old) × (to ≤ types.tokens-NEAR) }
{
    let len = (to - from) as u32;
    if len >= 4 || len == 3 && sum == 0 {
        let mean = sum.wrapping_add(len / 2) / len;
        let mean = if mean == 0 && sum > 0 { 1 } else { mean };
        let mut at = from;
        'counts: while at < to {
            counts[at] = mean;
            at += 1;
        }
    }
}

/// Makes counts that lie side by side and are nearly the same equal, so that their lengths make
/// runs, which a header tells in few bits. Long runs stay.
fn smooth(counts: &mut [u32])
    requires { length counts.old ≤ types.tokens-NEAR }
{
    let mut n = counts.len();
    'zeros: while n > 0 && counts[n - 1] == 0 {
        n -= 1;
    }
    // The group that begins at `start` has counts near to `level`.
    let (mut at, mut start, mut sum) = (0, 0, 0u32);
    let mut level = level_at(counts, 0);
    'runs: while at < n {
        let (count, mut end) = (counts[at], at + 1);
        'same: while end < n && counts[end] == count {
            end += 1;
        }
        if end - at >= if count == 0 { 5 } else { 7 } {
            level_out(counts, start, at, sum);
            (start, sum, level) = (end, 0, level_at(counts, end));
            at = end;
        } else {
            if count.wrapping_sub(level).wrapping_add(3) > 6 {
                level_out(counts, start, at, sum);
                (start, sum, level) = (at, 0, level_at(counts, at));
            }
            sum = sum.wrapping_add(count);
            at += 1;
        }
    }
    level_out(counts, start, n, sum);
}

pub(crate) fn smoothed(counts: &[u32; ALL]) -> [u32; ALL] {
    let mut even = *counts;
    smooth(&mut even[..NEAR]);
    smooth(&mut even[NEAR..]);
    even
}
