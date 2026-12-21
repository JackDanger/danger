// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A keyed type is held across an `await`. Its header and its body spell the key's `Drop` bound differently.

use core::marker::PhantomData;

pub trait Key<T> {
    ghost limit: { ℕ };
}

#[derive_where(Drop)]
#[keyed_by(Key)]
pub struct Keyed<T, K: Key<T>> {
    count: u8,
    of: PhantomData<(T, K)>,
    ghost small: { count ≤ K-Key.limit },
}

pub struct Free;

impl<T: Drop> Key<T> for Free {
    ghost limit = { 0 };
}

async fn pause() {}

pub async fn holds(_it: Keyed<u64, Free>) {
    pause().await;
}
