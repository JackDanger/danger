// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `Box` or a `Vec` in the default allocator can be held across an `await`, with no proof by hand.

async fn one() -> u8 {
    1
}

pub async fn given(boxed: Box<u8>, mut bytes: Vec<u8>) -> Vec<u8> {
    let byte = one().await;
    bytes.push(*boxed & byte);
    bytes
}

pub async fn made<T: Drop>(first: T, second: T) -> (Box<T>, Vec<T>) {
    let boxed = Box::new(first);
    let mut values = Vec::new();
    values.push(second);
    one().await;
    (boxed, values)
}

pub async fn lent(boxed: &mut Box<u8>, bytes: &mut Vec<u8>) {
    let byte = one().await;
    **boxed = byte;
    bytes.push(byte);
}
