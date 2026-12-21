// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Pair {
    type First;
    type Second;
}

impl Pair for u8 {
    type First = Option<Self::Second>;
    type Second = Option<<Self as Pair>::First>;
}
