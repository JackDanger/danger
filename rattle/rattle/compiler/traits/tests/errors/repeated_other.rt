// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// As in `repeated_parts.rt`, with another `Item` at the bottom.

use core::iter::Rev;
use core::slice::Iter;

trait Bytes<'a> {
    type All: DoubleEndedIterator<Item = &'a u8>;
}

struct Halves;

impl<'a> Bytes<'a> for Halves {
    type All = Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Iter<'a, u16>>>>>>>>>>>>>>>;
}
