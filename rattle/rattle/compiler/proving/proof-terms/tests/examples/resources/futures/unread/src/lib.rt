// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Futures that hold a reference to a tuple and never read it.

pub struct Unit;

impl Unit {
    pub async fn method(&self, _nested: &mut (u8, (u16, u8)), _slice: &[(u8,)]) {}
}

pub async fn plain(_pair: &(u32, u8)) {}

pub async fn generic<T>(_pair: &(T, u8), _nothing: &()) {}

pub async fn optional(_triple: Option<&(u8, u8, u8)>) {}

pub async fn awaiting() {
    let kept: Option<&(u8, u16)> = None;
    optional(None).await;
    let _ = kept;
}
