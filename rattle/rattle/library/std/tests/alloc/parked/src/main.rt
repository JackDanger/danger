// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pinned box becomes its address, and comes back.

use std::pin::PinBox;

#[total]
fn there_and_back<T>(boxed: PinBox<T>) -> PinBox<T>
    ensures { result ≡ boxed }
{
    unsafe { PinBox::from_raw(PinBox::into_raw(boxed)) }
}

fn main() -> u8 {
    *there_and_back(Box::pin(42))
}
