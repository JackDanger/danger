// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An object's round trip is proved. That damage is noticed is only tested.

use crate::programs::{declare, define, returns};
use object::{Batch, Object};
use pool::Pool;

fn chunks(pool: &Pool) -> Vec<Vec<u8>> {
    let batches = vec![
        Batch::new(vec![define("a", returns())]),
        Batch::new(vec![define("b", returns())]),
    ];
    let object = Object::from_batches(batches, vec![declare("c")]);
    object.to_chunks(pool).expect("it is small")
}

#[test]
fn a_damaged_or_short_object_is_refused() {
    let pool = Pool::new(1);
    let file: Vec<u8> = chunks(&pool).concat();
    assert!(Object::from_bytes(&file, &pool).is_some());

    for index in 0..file.len() {
        let mut damaged = file.clone();
        damaged[index] ^= 1;
        assert!(Object::from_bytes(&damaged, &pool).is_none());
        assert!(Object::from_bytes(&file[..index], &pool).is_none());
    }
}

#[test]
fn swapped_blocks_are_refused() {
    let pool = Pool::new(1);
    let mut parts = chunks(&pool);
    assert!(parts.len() == 4);
    parts.swap(0, 1);

    let file: Vec<u8> = parts.concat();
    assert!(Object::from_bytes(&file, &pool).is_none());
}
