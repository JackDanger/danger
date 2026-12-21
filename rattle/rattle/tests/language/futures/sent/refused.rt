// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use jobs::{Job, delayed, passes, pause, run, stays};
use std::cell::Cell;
use std::future::Future;
use std::rc::Rc;
use std::sync::Mutex;

fn send<T: Send + Drop>(_value: T) {}

fn share<T: Sync + Drop>(_value: T) {}

async fn holds_an_rc() {
    let _shared = Rc::new(1u8);
    pause().await;
}

async fn holds_a_guard(mutex: &Mutex<u8>) {
    let _guard = mutex.lock();
    pause().await;
}

async fn from_the_last_turn() {
    let mut _shared;
    loop {
        pause().await;
        _shared = Rc::new(1u8);
    }
}

fn directly() {
    send(holds_an_rc());
}

fn with_a_lock(mutex: &Mutex<u8>) {
    send(holds_a_guard(mutex));
}

fn through_a_block_and_a_closure() {
    let future = async { from_the_last_turn().await };
    send(move || drop(future));
}

fn sent_but_not_shared() {
    share(async { passes(Cell::new(1u8)).await });
}

fn of_another_crate() {
    send(stays());
}

fn by_an_associated_type() {
    send(delayed(async { Rc::new(1u8) }));
}

fn by_a_parameter<J: Job + Send + Sync + Drop>(job: J) {
    send(run(job));
}

async fn keeps_the_rest() {
    let pair = Some((String::new(), Rc::new(1u8)));
    if let Some((_text, _)) = pair {
        pause().await;
    }
}

fn in_an_unpacked_enum() {
    send(keeps_the_rest());
}

fn pair() -> (impl Drop, impl Drop) {
    (1u8, Rc::new(1u8))
}

fn the_second_of_two() {
    let (first, second) = pair();
    send(first);
    send(second);
}

trait SentJob {
    fn start() -> impl Future<Output = ()> + Send;
}

impl SentJob for u8 {
    async fn start() {
        holds_an_rc().await
    }
}

async fn the_rest_of_a_box() {
    let mut pair;
    loop {
        pause().await;
        pair = Box::new((String::new(), Rc::new(1u8)));
        drop(pair.0);
    }
}

async fn the_rest_of_an_array() {
    let mut both;
    loop {
        pause().await;
        both = [Rc::new(1u8), Rc::new(2u8)];
        let [_first, _] = both;
    }
}

fn left_in_a_box() {
    send(the_rest_of_a_box());
}

fn left_in_an_array() {
    send(the_rest_of_an_array());
}

trait Sent: Send {
    type Receipt;
}

impl<T: Send> Sent for T {
    type Receipt = u8;
}

#[derive(Drop)]
struct Parcel<T, R>(T, R);

// A `Parcel<T, u8>` doesn't show that `T` is `Sent`.
unsafe impl<T: Sent> Send for Parcel<T, T::Receipt> {}

fn wrapped<T: Drop + 'static>(value: T) -> impl Drop {
    Parcel(value, 0u8)
}

fn past_an_associated_type() {
    send(wrapped(1u8));
    send(wrapped(Rc::new(1u8)));
}

#[derive(Drop)]
struct Lasting<T>(T);

unsafe impl<T: 'static> Send for Lasting<T> {}

async fn in_a_closure(number: u8) {
    let reads = Lasting(|| number);
    pause().await;
    (reads.0)();
}

#[derive(Drop)]
struct Fixed<'a, T: 'a>(T, *mut &'a u8);

unsafe impl<'a, T: 'a> Send for Fixed<'a, T> {}

async fn by_subtyping(fixed: Fixed<'static, &'static u8>, number: &u8) {
    let mut shorter = fixed;
    shorter.0 = number;
    pause().await;
    let _number = *shorter.0;
}

struct Guard<'a, T>(&'a T);

unsafe impl<'a, T: 'a> Send for Guard<'a, T> {}

#[derive(Drop)]
struct LikeAGuard<T>(T);

unsafe impl<T> Send for LikeAGuard<T>
where
    Guard<'static, T>: Send,
{}

fn by_another_type(number: &u8) {
    let held = LikeAGuard(number);
    send(async move { drop(held) });
}

fn captures_a_borrow() {
    send(in_a_closure(1));
}

fn shortens_a_borrow(fixed: Fixed<'static, &'static u8>, number: &u8) {
    send(by_subtyping(fixed, number));
}
