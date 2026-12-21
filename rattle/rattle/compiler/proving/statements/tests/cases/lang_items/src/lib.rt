// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A core whose lang items aren't what the compiler expects. It has no `Drop` and no `Poll`.

#[lang = "prelude"]
pub mod prelude {}

#[lang = "dyn_drop"]
pub unsafe trait DynDrop {}

pub fn needs_drop<D: DynDrop>() {}

#[lang = "context"]
pub struct Context<'a>(&'a u8);

#[lang = "future"]
pub trait Future {
    type Output;

    fn poll(&pin mut self, context: &mut Context<'_>) -> u8;

    fn finish(pin self);
}

pub async fn needs_poll() {}

#[lang = "fn_once"]
pub trait FnOnce<Arguments> {
    type Output;
}

pub trait NeedsCall: FnOnce() -> u8 {}

impl NeedsCall for fn() -> u8 {}

#[lang = "send"]
pub unsafe trait Send {
    fn send(&self);
}

pub trait Clone {}

impl Clone for u8 {}

#[lang = "copy"]
pub trait Copy: Clone {}

pub trait NeedsClone: Copy {}

impl NeedsClone for u8 {}
