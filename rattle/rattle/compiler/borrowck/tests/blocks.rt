// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::future::Future;

fn spawn<F: Future + 'static>(_: F) {}
fn lasting<T: 'static>(_: &u8, make: impl FnOnce() -> T + 'static) -> impl Future<Output = T> + 'static { async move { make() } }
fn reading<'a>(it: &'a u8, _: &u8) -> impl Future<Output = u8> + 'a { async move { *it } }
fn unpromised(it: &u8) -> impl Future<Output = u8> { async move { *it } }

fn promised(key: &u8) { let it = lasting(key, || 1u8); spawn(async move { it.await }) }
fn uncaptured(key: &u8) { let copy = *key; spawn(async move { copy }) }
fn closure(key: &u8) { let copy = *key; let get = move || copy; spawn(async move { get() }) }
fn other_argument(key: &u8) { let it = reading(&1, key); spawn(async move { it.await }) }
fn generic<T: Clone>(key: &u8, _: T) { let it = lasting(key, || 1u8); spawn(async move { it.await }) }

fn bad_reference(key: &u8) { spawn(async move { *key }) }
fn bad_local() { let byte = 1u8; spawn(async { byte }) }
fn bad_beside(key: &u8) { let it = (lasting(key, || 1u8), key); spawn(async move { let all = it; *all.1 }) }
fn bad_promised(key: &u8) { let it = reading(key, &1); spawn(async move { it.await }) }
fn bad_unpromised(key: &u8) { let it = unpromised(key); spawn(async move { it.await }) }
fn bad_closure(key: &u8) { let get = move || *key; spawn(async move { get() }) }
fn bad_block(key: &u8) { let it = async move { *key }; spawn(async move { it.await }) }
fn bad_object<'a>(it: Box<dyn Fn() + 'a>) { spawn(async move { it() }) }
