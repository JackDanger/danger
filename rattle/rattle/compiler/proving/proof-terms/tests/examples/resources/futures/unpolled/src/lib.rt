// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A future that is dropped unpolled after a join. Its drop ends, and doesn't panic, by the caller's bounds.

#![total]

pub trait Step {
    fn step();
}

pub struct Twice<T>(T);

impl<T: Step> Step for Twice<T> {
    fn step() {
        T::step();
        T::step()
    }
}

async fn later<T: Step>() {
    T::step()
}

pub fn at_once<T: Step>() {
    let _future = later::<T>();
}

pub fn after_a_join<T: Step>(flag: bool) {
    if flag {
        T::step()
    }
    let _own = later::<T>();
    let _wrapped = later::<Twice<T>>();
}

#[partial]
#[never_panics]
pub fn only_never_panics<T: Step>(flag: bool) {
    if flag {
        T::step()
    }
    let _future = later::<T>();
}

pub async fn in_a_future<T: Step>(flag: bool) {
    if flag {
        T::step()
    }
    let _future = later::<T>();
}
