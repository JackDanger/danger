// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Locks with a level, which an `async fn` takes and releases between its `await`s.

use core::future::Future;
use std::sync::{Leveled, Mutex};

async fn pause() {}

pub async fn set(mutex: &Mutex<u8, Leveled>) {
    let mut guard = mutex.lock();
    *guard = 1;
    guard.unlock();
    pause().await;
}

pub async fn dropped(mutex: &Mutex<u8, Leveled>, go: bool) -> u8 {
    pause().await;
    let found = {
        let mut guard = mutex.lock();
        if go {
            *guard = 2;
        }
        if *guard == 0 {
            return 1;
        }
        *guard
    };
    pause().await;
    found
}

pub async fn wait_for(mutex: &Mutex<bool, Leveled>) {
    loop {
        let is_set = *mutex.lock();
        if is_set {
            return;
        }
        pause().await;
    }
}

pub async fn nested(from: &Mutex<bool, Leveled>, to: &Mutex<bool, Leveled>)
    requires { specs.MayLock to.now (specs.limit_under from.now) }
{
    pause().await;
    let outer = from.lock();
    let mut inner = to.lock();
    *inner = *outer;
    inner.unlock();
    outer.unlock();
}

pub async fn after<F: Future<Output = u8> + Drop>(mutex: &Mutex<u8, Leveled>, work: F) {
    let value = work.await;
    *mutex.lock() = value;
}

pub async fn again(mutex: &Mutex<u8, Leveled>, go: bool) {
    *mutex.lock() = 1;
    if go {
        Box::pin(again(mutex, false)).await;
    }
}

#[never_panics]
async fn calm_pause() {}

#[never_panics]
pub async fn calmly(mutex: &Mutex<u8, Leveled>) {
    calm_pause().await;
    *mutex.lock() = 1;
    mutex.lock().unlock();
}

pub async fn with_no_level(mutex: &Mutex<u8, Leveled>)
    requires { mutex.now ≡ None }
{
    let guard = mutex.lock();
    pause().await;
    guard.unlock();
}

pub async fn plain(mutex: &Mutex<u8>) {
    let guard = mutex.lock();
    pause().await;
    guard.unlock();
}
