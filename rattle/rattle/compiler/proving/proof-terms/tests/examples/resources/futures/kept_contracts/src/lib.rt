// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A future keeps the contracts of the pointers and `dyn`s among its arguments, and their ghost parameters.

use std::fs::File;

async fn pause() {}

pub async fn by_pointer(step: fn(u8) -> u8) -> u8
    requires { step-fn.pre step 1 }
{
    pause().await;
    step(1)
}

pub async fn passes_on(step: fn(u8) -> u8) -> u8
    requires { step-fn.pre step 1 }
{
    by_pointer(step).await
}

pub trait Gauge {
    ghost limit: { ℕ } = { 256 };

    fn read(&self) -> u8
        ensures { result < limit };
}

pub async fn by_dyn(gauge: &dyn Gauge) -> u8
    ensures { result < dyn-Gauge.limit }
{
    pause().await;
    gauge.read()
}

pub async fn awaits_it(gauge: &dyn Gauge) -> u8
    ensures { result < dyn-Gauge.limit }
{
    by_dyn(gauge).await
}

pub async fn holds_a_file<T: Drop>(_file: &File, value: T) -> T {
    pause().await;
    value
}

pub async fn lends_a_file(file: &File) -> u8 {
    holds_a_file(file, 1).await
}

pub async fn no_file() -> Option<File> {
    None
}

pub async fn still_no_file() -> Option<File> {
    no_file().await
}

fn same(value: u8) -> u8 {
    value
}

/// Its output has the default contract, as any result does.
pub async fn pick() -> fn(u8) -> u8 {
    same
}

async fn look<T: Drop>(_value: &T) {}

/// What is known of the first future cites the `dyn`'s source, and outlasts a cut.
pub async fn lends_a_dyn(gauge: Box<dyn Gauge + Drop>) {
    look(&gauge).await;
    pause().await;
}
