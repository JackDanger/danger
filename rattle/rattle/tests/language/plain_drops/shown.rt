// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Option` and the types like it answer by their fields, and each other value is dropped once.

#![dialect(Rust)]

use std::cmp::Reverse;
use std::mem::needs_drop;
use std::ops::{Bound, ControlFlow};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::Poll;

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Loud;

impl Drop for Loud {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

const IN_A_CONSTANT: [bool; 2] = [needs_drop::<Option<u8>>(), needs_drop::<Result<u8, Loud>>()];

/// Drops three values that `make` gives, in generic code.
fn count<T>(name: &str, make: impl Fn() -> T) {
    let before = DROPS.load(Ordering::Relaxed);
    let mut all = vec![make(), make(), make()];
    all.truncate(1);
    drop(all);
    let drops = DROPS.load(Ordering::Relaxed) - before;
    println!("{name}: {} {drops}", needs_drop::<T>());
}

fn count_forms<T>(make: impl Fn() -> T) {
    count("some", || Some(make()));
    count("none", || None::<T>);
    count("ok", || Ok::<T, u8>(make()));
    count("err", || Err::<u8, T>(make()));
    count("either", || Err::<T, T>(make()));
    count("beside", || Ok::<T, Loud>(make()));
    count(
        "nested",
        || Some(Ok::<_, ()>((Some(make()), [Some(make())]))),
    );
    count("boxed", || Some(Box::new(make())));
    count("ready", || Poll::Ready(make()));
    count("reverse", || Reverse(make()));
    count("break", || ControlFlow::<T, u8>::Break(make()));
    count("continue", || ControlFlow::<u8, T>::Continue(make()));
    count("bound", || Bound::Included(make()));
    count("range", || make()..make());
    count("from", || make()..);
    count("to", || ..make());
    count("through", || ..=make());
}

fn main() {
    count_forms(|| 1u8);
    count_forms(|| Loud);
    println!("{IN_A_CONSTANT:?}");
}
