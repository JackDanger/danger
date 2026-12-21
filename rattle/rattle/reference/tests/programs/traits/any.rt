// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 7

use core::any::Any;

fn main() -> u8 {
    let text = String::new();
    let (first, second): (&dyn Any, &dyn Any) = (&text, &1usize);
    if first.is::<u8>() || second.is::<u64>() {
        std::rt::panic(std::eager_args!("wrong type"));
    }
    if first.is::<String>() && second.is::<usize>() { 7 } else { 0 }
}
