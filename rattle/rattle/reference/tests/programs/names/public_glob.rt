// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 13

mod source {
    pub const A: u8 = 1;
    pub const B: u8 = 100;
    pub fn c() -> u8 { 10 }
}

mod middle {
    pub use super::source::*;
    pub const B: u8 = 2;
}

mod outer { pub use super::middle::*; }

use outer::c;

fn main() -> u8 { outer::A + outer::B + c() }
