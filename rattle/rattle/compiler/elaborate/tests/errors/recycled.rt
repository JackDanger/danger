// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// The first function leaves spare tables, which the second one's closures are then written into.
fn a() { let x = 2..5u8; &1; &1; &1; &1; x; x; }
fn main() { let mut v = vec![]; let r = v.resize_with(3+1, { let h = Box::new(9); move || { &h; Box::new(1) } }); v.resize_with(3+1, { let h = Box::new(9); move || { &h; Box::new(1) } }); }
