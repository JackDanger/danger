// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 131

fn test() -> u8 {
let t = Txt("hello"); let r = &t; let f = || size(r) + t.as_bytes()[1]; f() + size(&t) + size(&*t) + size(&&t) + (*t == *"hello") as u8 + match &*t { "he" => 50, "hello" => 7, _ => 90 } + match Some(t.0) { Some("x" | "hello") => 2, _ => 60 }
}
#[derive(Drop)] struct Txt(&'static str);
impl core::ops::DerefStr for Txt { fn deref(&self) -> &str { self.0 } }
fn size(s: &str) -> u8 { s.len() as u8 }
fn main() -> u8 { test() }
