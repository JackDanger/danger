// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! As much of a library as the other crate needs.

#[lang = "prelude"]
pub mod prelude {}

#[lang = "local"]
pub struct Local<T>(pub T);

#[thread_local]
pub static POOL: Local<u8>;
