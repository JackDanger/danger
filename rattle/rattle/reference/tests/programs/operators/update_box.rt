// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 58

#[derive(Drop)] struct S { a: Box<u8>, b: Box<u8>, c: u8 }
fn make() -> S { S { a: Box::new(1), b: Box::new(2), c: 3 } }
fn test() -> u8 { let s = make(); let t = S { a: Box::new(10), ..s }; let u = S { c: 40, ..make() }; *s.a + *t.a + *t.b + t.c + u.c + *u.b }
fn main() -> u8 { test() }
