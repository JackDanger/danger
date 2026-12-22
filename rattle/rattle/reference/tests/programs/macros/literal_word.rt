// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 1

#![dialect(Rust)]
macro_rules! op { (add) => { 1u8 }; ($o:ident) => { 2u8 }; }
macro_rules! m { () => { op!(add) } }
fn main() -> u8 { let add = 0u8; m!() + add }
