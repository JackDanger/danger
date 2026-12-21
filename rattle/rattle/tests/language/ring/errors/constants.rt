// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use a::{Bounded, CAPACITY};

struct Both<A, B>(A, B);

impl<A: Bounded, B: Bounded> Bounded for Both<A, B> {
    const LIMIT: usize = A::LIMIT + B::LIMIT;
}

impl<A, B> Both<A, B> {
    const EMPTY: Option<A> = None;
}

const TOO_FEW: usize = CAPACITY - 4;
const COMPARES: bool = "a" < "b";

const LENGTH: usize = TABLE[0];
const TABLE: [usize; LENGTH] = [1];
