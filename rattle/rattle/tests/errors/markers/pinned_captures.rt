// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure can't pin what it captures, since nothing would then keep that in place.

#[derive(Drop)]
struct Fixed;

impl !Unpin for Fixed {}

fn keep<T>(_: &pin mut T) {}

fn by_borrow(mut fixed: Fixed) -> Fixed {
    (|| keep(&pin mut fixed))();
    fixed
}

fn by_move(mut fixed: Fixed) {
    let mut pins = move || keep(&pin mut fixed);
    pins();
    let moved = pins;
}

// These two are accepted.

fn pinned_outside(mut fixed: Fixed) {
    let pinned = &pin mut fixed;
    (move || keep(pinned))();
}

fn may_move(mut number: u8) -> u8 {
    (|| keep(&pin mut number))();
    number
}
