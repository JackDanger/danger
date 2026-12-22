// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: neither an impl's type nor its trait is from this crate

struct N;
impl Clone for Option<N> {
    fn clone(&self) -> Self { None }
}
fn main() -> u8 { 0 }
