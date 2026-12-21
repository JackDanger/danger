// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

fn g<T: Send>() {}
fn h<T: Sync, U: Send>() { g::<(&T, &mut U, [U; 2], fn(*mut u8))>(); }
fn main() -> u8 { 0 }
