// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: imports depend on each other

mod a {
    pub const K: u8 = 1;
    pub const V: u8 = 2;
}

use a::*;
use K as V;
use V as K;

fn main() -> u8 { K }
