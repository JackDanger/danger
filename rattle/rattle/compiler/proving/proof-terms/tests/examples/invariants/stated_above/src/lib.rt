// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Another crate has a `Copy` type's `facts` too.

use stated::Digit;

pub fn copied(digit: &Digit) -> (Digit, Digit)
    ensures { result.0 + result.1 < 19 }
{
    (*digit, *digit)
}

pub fn reset(mut digit: Digit) -> Digit
    ensures { result < 10 }
{
    digit.reset();
    digit
}
