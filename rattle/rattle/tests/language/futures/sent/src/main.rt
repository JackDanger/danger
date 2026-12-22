// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Futures that start on one thread and finish on another.

use jobs::{Job, adds, counted, delayed, passes, pause, run};
use std::cell::Cell;
use std::future::Future;
use std::ptr::null;
use std::rc::Rc;
use std::task::{Context, Poll, Waker};
use std::thread;

fn elsewhere<F: Future<Output = u8> + Send + Drop + 'static>(future: F) -> u8 {
    thread::spawn(move || finish(future)).join()
}

fn finish<F: Future<Output = u8> + Drop>(mut future: F) -> u8 {
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return output;
        }
    }
}

struct Constant;

impl Drop for Constant {
    fn drop(&mut self) {}
}

impl Job for Constant {
    async fn run(&self) -> u8 {
        counted(1).await
    }
}

trait SentJob {
    fn start(value: u8) -> impl Future<Output = u8> + Send + Drop + 'static;
}

impl SentJob for Constant {
    async fn start(value: u8) -> u8 {
        counted(value).await
    }
}

/// The `Rc` has room in the frame, since one path drops it.
async fn moves_first(stops: bool) -> u8 {
    let shared = Rc::new(0u8);
    if stops {
        return 0;
    }
    drop(shared);

    let cell = Cell::new(1);
    pause().await;
    cell.get()
}

/// Only the other branch reads the pointer, whatever loop comes later.
async fn before_another_loop(pauses: bool) -> u8 {
    for _ in 0..2u8 {
        let pointer: *const u8 = std::ptr::null();
        if pauses {
            pause().await;
        } else {
            let _copy = pointer;
        }
    }
    for _ in 0..2u8 {}
    0
}

/// Each turn sets the pointer again before it can leave.
async fn set_in_the_loop() -> u8 {
    let (mut pointer, mut turns): (*const u8, u8);
    turns = 0;
    loop {
        pointer = std::ptr::null();
        if turns == 1 {
            break;
        }
        turns += 1;
        pause().await;
    }
    pointer.is_null() as u8
}

/// What is left of the box ends with each turn.
async fn empties_a_box_each_turn() -> u8 {
    let mut turns = 0;
    while turns < 1 {
        pause().await;
        let pair = Box::new((String::new(), Rc::new(0u8)));
        drop(pair.0);
        turns += 1;
    }
    turns
}

async fn empties_a_box_afterward() -> u8 {
    let mut pair;
    pause().await;
    loop {
        pair = Box::new((String::new(), Rc::new(1u8)));
        drop(pair.0);
        if *pair.1 == 1 {
            return 1;
        }
    }
}

async fn sends_another() -> u8 {
    pause().await;
    elsewhere(moves_first(false))
}

#[derive(Drop)]
struct Guard<'a, T>(&'a T, *const u8);

unsafe impl<'a, T: Sync + 'a> Send for Guard<'a, T> {}

async fn holds_a_guard<T: Copy>(value: &T) -> T {
    let guard = Guard(value, null());
    pause().await;
    *guard.0
}

#[derive(Drop)]
struct Task<F>(F, *const u8);

unsafe impl<F: Fn() -> u8 + Send + 'static> Send for Task<F> {}

async fn holds_a_task(number: u8) -> u8 {
    let task = Task(move || number, null());
    pause().await;
    (task.0)()
}

fn main() {
    assert_eq!(elsewhere(counted(1)), 1);
    assert_eq!(elsewhere(passes(1)), 1);
    assert_eq!(elsewhere(delayed(async { 1 })), 1);
    assert_eq!(elsewhere(async { run(Constant).await }), 1);
    assert_eq!(elsewhere(run(Constant)), 1);
    assert_eq!(elsewhere(Constant::start(1)), 1);
    assert_eq!(elsewhere(sends_another()), 1);
    assert_eq!(elsewhere(before_another_loop(true)), 0);
    assert_eq!(elsewhere(set_in_the_loop()), 1);
    assert_eq!(elsewhere(empties_a_box_each_turn()), 1);
    assert_eq!(elsewhere(empties_a_box_afterward()), 1);
    assert_eq!(elsewhere(holds_a_guard(&1)), 1);
    assert_eq!(elsewhere(holds_a_task(1)), 1);

    let function = adds(1);
    assert_eq!(elsewhere(async move { function(0) }), 1);
}
