// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: an impl and its trait differ in safety

struct Holder<T>(T);
impl<#[may_dangle] T: Drop> Drop for Holder<T> { fn drop(&mut self); }
fn main() -> u8 { 0 }
