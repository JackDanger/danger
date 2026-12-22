// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a macro in a body names a variable of that body

fn x() -> u8 { 50 }

fn main() -> u8 {
    let x = || 70u8;
    macro_rules! call { () => { x() } }
    call!()
}
