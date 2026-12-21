// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements and blocks that are proved by hand, and starred clauses.

fn through_a_pointer(target: &mut u8, value: u8)
    ensures { target.new ≡ value }
{
    let mut place = *target;
    'raw: {
        let pointer = &raw mut place;
        unsafe { *pointer = value; }
    }
    *target = place;
}

fn unlabeled(mut place: u8) -> u8
    ensures { result ≡ place }
{
    let kept = place;
    let pointer = &raw mut place;
    kept
}

fn touch(_: &mut [u8]) {}

/// The loop's head has a new value for all of `pair`.
fn in_a_loop(pair: &mut (&mut [u8], u8), again: bool)
    requires { again ≡ false }
{
    while again {
        touch(pair.0);
        'write: {
            pair.1 = 1;
        }
    }
}

unsafe fn keep_rest(flag: bool) -> bool
    requires* { specs.nothing }
    ensures* { specs.nothing }
    ensures { result ≡ flag }
{
    let mut kept = false;
    'copy: {
        kept = flag;
    }
    while kept {
        kept = false;
    }
    flag
}

unsafe fn write_byte(target: *mut u8, value: u8, mut again: bool)
    requires* { specs.room_at specs.byte target }
    ensures* { specs.value_at specs.byte target value-model }
{
    while again {
        again = false;
    }
    'store: {
        unsafe { *target = value; }
    }
}
