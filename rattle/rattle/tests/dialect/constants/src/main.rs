// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

mod blocks;
mod functions;
mod strings;
mod tables;
mod traits;

fn main() {
    blocks::check();
    functions::check();
    strings::check();
    tables::check();
    traits::check();
}
