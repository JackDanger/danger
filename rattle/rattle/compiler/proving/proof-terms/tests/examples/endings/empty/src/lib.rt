// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum with no variants.

#![total]

#[derive(Clone, Copy, PartialEq, PartialOrd)]
pub enum Void {}

#[derive(Clone, Drop)]
enum Owning {}

fn absurd<T>(void: Void) -> T {
    match void {}
}

fn absurd_behind(void: &Void) -> u8 {
    match *void {}
}

fn unwrap(outcome: Result<u8, Void>) -> u8 {
    match outcome {
        Ok(number) => number,
        Err(void) => match void {},
    }
}

fn leave_out(outcome: Result<u8, Void>) -> u8 {
    let Ok(number) = outcome;
    number
}

fn leave_out_inside(pair: (u8, Result<u8, !>)) -> u8 {
    let _in_memory = &pair;
    match pair.1 {
        Ok(number) => number,
    }
}

#[derive(Clone, Copy)]
enum Reply<T> {
    Refused(u8, Void),
    Given(T),
}

fn leave_out_first<T: Copy>(reply: Reply<T>) -> T {
    let Reply::Given(it) = reply;
    it
}

fn peek(outcome: &Result<u8, Void>) {
    if let Err(void) = outcome {
        absurd_behind(void);
    }
}

fn one() -> u8 {
    unwrap(Ok(1))
}

fn use_never(outcome: Result<u8, !>) -> u8 {
    match outcome {
        Ok(number) => number,
        Err(never) => never,
    }
}

fn share<T: Copy + Sync>(it: &T) -> T {
    *it
}

fn share_never(outcome: &Result<u8, !>) -> [Result<u8, !>; 2] {
    [*outcome, share(outcome)]
}
