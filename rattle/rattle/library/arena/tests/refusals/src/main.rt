// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An allocator with no room gives `Err`, and the caller's values survive.

use arena::Arena;
use std::alloc::{Allocator, Global};

fn main() -> u8 {
    // The host refuses the first size, and the second is too large to ask for.
    let mut bytes = Vec::new();
    bytes.push(7u8);
    for size in [1 << 60, !0] {
        assert!(Global.allocate(size, 1).is_err());
        assert!(Arena::new_in(size, Global).is_err());
        assert!(bytes.try_reserve(size).is_err());
    }
    bytes.push(8);
    assert!(bytes == [7, 8]);

    let Ok(mut arena) = Arena::new_in(1, Global) else { return 1 };
    assert!(Box::try_new_in(1u8, &*arena).is_ok());
    assert!(matches!(Box::try_new_in(2u8, &*arena), Err(2)));
    assert!(matches!(Vec::new_in(&*arena).try_push(3u8), Err(3)));
    arena.reset();
    assert!(Box::try_new_in(4u8, &*arena).is_ok());
    0
}
