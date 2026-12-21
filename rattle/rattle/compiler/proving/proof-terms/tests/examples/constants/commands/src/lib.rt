// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant that points to an unconfined function is unconfined, and so is one that uses it.

#![dialect(Rust)]

fn save() {}

const SAVE: (&str, Option<fn()>) = ("save", Some(save));

pub const NAME: &str = SAVE.0;
