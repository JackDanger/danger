// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

mod a { pub trait T {} }
mod b {
    pub struct S;
    impl crate::a::T for Box<S> {}
}
fn main() -> u8 { 0 }
