// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 22

#![dialect(Rust)]

trait Counted { const N: u8 = 1; }

struct Two;

impl Counted for Two { const N: u8 = 2; }

fn get(it: &u8) -> u8 { *it }

fn main() -> u8 { 10 * Two::N + get(&Two::N) }
