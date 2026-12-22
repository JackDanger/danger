// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each error names its cause, and not what waits for that.

trait Pair {
    type First;
    type Second;
}

struct Ahead<I: Iterator>(I);

impl Pair for u8 {
    type First = Option<Self::Second>;
    type Second = Ahead<u8>;
}

impl Pair for u16 {
    type First = Option<Self::Second>;
    type Second = Missing;
}

trait Marked {}

impl<I> Marked for Ahead<I> where Self: Pair {}
