// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `&'static str` is `Any`.

#![dialect(Rust)]

use std::any::Any;
use std::process::ExitCode;

fn length(payload: &(dyn Any + Send)) -> usize {
    if let Some(text) = payload.downcast_ref::<&str>() {
        text.len()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.len()
    } else {
        0
    }
}

fn replace(value: &mut dyn Any) {
    if let Some(text) = value.downcast_mut::<&'static str>() {
        *text = "four";
    }
}

fn main() -> ExitCode {
    let mut text = "a";
    replace(&mut text);
    let boxed: Box<dyn Any + Send> = Box::new(String::from("abc"));
    ExitCode::from((length(&text) + length(&*boxed) + length(&1u8)) as u8)
}
