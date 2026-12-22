// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: it is defined twice

#[unsafe(defines(declared::add))]
fn add(a: u32, b: u32) -> u32 { a + b }

#[unsafe(defines(declared::add))]
fn add(a: u32, b: u32) -> u32 { b + a }
