// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An impl's method can't use a bound that it leaves out.

trait Make {
    fn make<T: Default>(&self) -> T;
}

impl Make for u8 {
    fn make<T>(&self) -> T {
        T::default()
    }
}
