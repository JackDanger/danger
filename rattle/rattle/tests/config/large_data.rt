// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its statics take over 8 GB, so its code reaches them through stubs.

use std::cell::UnsafeCell;
use std::thread;

const ROOM_BYTES: usize = 2_200_000_000;

#[derive(Drop)]
enum Constant {
    Small(u8),
    Large([u8; ROOM_BYTES]),
}

#[derive(Drop)]
enum Variable {
    Empty,
    Full(UnsafeCell<[u8; ROOM_BYTES]>),
}

unsafe impl Sync for Variable {}

static THIRTY: Constant = Constant::Small(30);
static TO_TEN: &'static Constant = &Constant::Small(10);
static FIRST: Variable = Variable::Empty;
static SECOND: Variable = Variable::Empty;
static TO_SECOND: &'static Variable = &SECOND;

fn last_byte(variable: &Variable) -> *mut u8 {
    unsafe { (variable as *const Variable as *mut u8).add(ROOM_BYTES) }
}

fn main() -> u8 {
    let (Constant::Small(thirty), Constant::Small(ten)) = (&THIRTY, TO_TEN) else {
        return 1;
    };
    thread::join(
        || unsafe { *last_byte(&FIRST) = 2 },
        || unsafe { *last_byte(&SECOND) = *thirty + *ten },
    );
    unsafe { *last_byte(&FIRST) + *last_byte(TO_SECOND) }
}
