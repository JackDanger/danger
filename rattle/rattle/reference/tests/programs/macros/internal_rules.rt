// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 4

#![dialect(Rust)]
macro_rules! m { (@go) => { 1u8 }; (@go $h:tt $($r:tt)*) => { 1 + m!(@go $($r)*) }; ($($r:tt)*) => { 100u8 }; }
fn main() -> u8 { m!(@go a b c) }
