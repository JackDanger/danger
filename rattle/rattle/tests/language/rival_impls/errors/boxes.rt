// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A box counts as what it holds, but for the traits that describe the box itself.

#[derive(Drop)]
struct Local;

impl<T: Drop> lookup::Keeps<Local> for Box<T> {}

impl Copy for Box<Local> {}

fn main() {}
