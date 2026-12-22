// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ways into a join or a loop differ in what is left to drop, and in which of its lifetimes have ended.

fn set_in_a_loop(target: &mut u8, again: bool) {
    let mut boxed: Box<&mut u8>;
    while again {
        boxed = Box::new(&mut *target);
    }
}

fn released_in_a_loop(target: &mut u8, again: bool) {
    let mut outcome: Result<&mut u8, Box<u8>>;
    while again {
        outcome = Ok(&mut *target);
    }
}

fn lent_anew_in_a_loop(mut byte: u8, again: bool) -> u8 {
    let mut seen = &byte;
    let boxed = Box::new(seen);
    while again {
        byte = 0;
        seen = &byte;
    }
    *seen
}

fn each_arm_ends_one(mut left: u8, mut right: u8, is_left: bool) -> u8 {
    let (mut first, mut second) = (&left, &right);
    let boxed = Box::new((first, second));
    if is_left {
        left = 0;
        first = &left;
    } else {
        right = 0;
        second = &right;
    }
    *first & *second
}

fn perhaps_moved_by_a_closure(pair: (&mut u8, Box<u8>), is_moved: bool) {
    let finish = || {
        if is_moved {
            drop(pair);
        }
    };
    finish();
}

fn refilled_by_a_closure(mut boxed: Box<u8>, again: bool) {
    let finish = move || {
        while again {
            drop(boxed);
            boxed = Box::new(0);
        }
    };
    finish();
}

fn typed_by_path(first: &mut u8, second: &mut u8, mut byte: u8, again: bool) {
    let mut kept = Box::new(&mut *first);
    let mut passed: Box<&mut u8>;
    while again {
        passed = Box::new(&mut byte);
        kept = passed;
        passed = Box::new(&mut *second);
    }
    let _address = &second;
    kept = kept;
}

fn emptied_on_one_path(outer: &u8, left: u8, right: u8, again: bool) -> u8 {
    let (mut chosen, mut stored) = (&left, outer);
    let mut store = || stored = &left;
    store();
    if again {
        chosen = stored;
        chosen = &right;
        while again {}
    }
    *chosen
}

fn slice_moved_on_one_path(pair: (u8, &mut [u8]), is_moved: bool) {
    if is_moved {
        drop(pair.1);
    }
    while is_moved {}
}

fn only_overwritten<'a>(slot: &mut &'a mut u16, other: &'a mut u16) {
    *slot = other;
}
