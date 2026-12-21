// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// None of these is supported yet.

trait Family {
    type Of<T>;
    type Bytes;
}

trait Arrays {
    type Of<const N: usize>;
}

trait Cloning<T> {
    type Item<'a> where T: Clone;
}

impl Family for u8 {
    type Of<T> = T;
    type Bytes = Self::Of<u8>;
}

struct Fixed<F: Family<Of<u8> = u8>>(F);
