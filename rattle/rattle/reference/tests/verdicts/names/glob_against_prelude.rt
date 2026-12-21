// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: an import names nothing that is visible

mod a {
    pub enum Option { A }
}

use a::*;
use Option::A;

fn main() -> u8 { 0 }
