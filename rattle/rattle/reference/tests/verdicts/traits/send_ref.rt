// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

fn g<T: Send>() {}
fn h<T: Send>() { g::<&T>(); }
fn main() -> u8 { 0 }
