// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these would be the pointee's method, where a reader expects the pointer's.

use std::cell::Cell;
use std::pin::Pin;

fn set(cell: Pin<&mut Cell<u8>>) {
    cell.set(Default::default());
}

fn as_ref(slot: &Pin<Box<Option<u8>>>) {
    slot.as_ref();
}
