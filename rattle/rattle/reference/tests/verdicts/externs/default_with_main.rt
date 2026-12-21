// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: it is defined twice

macro_rules! entry { () => { fn main() -> u8 { 0 } }; }

entry!();

#[unsafe(defines(std::alloc::program::Held))]
type Held = u8;
