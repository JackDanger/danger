// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a Copy type has a written drop

#[derive(Clone, Copy)]
struct N;
impl Drop for N {
    fn drop(&mut self) {}
}
fn main() -> u8 { 0 }
