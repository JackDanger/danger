// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

struct Holder<T>(T);
unsafe impl<#[may_dangle] T: Drop> Drop for Holder<T> { fn drop(&mut self); }
fn main() -> u8 { 0 }
