// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Same<level m>(Option<Box<Other<m>>>);

struct Other<level n>(Same<n>);

struct Swaps<level m, level n>(Option<Box<Swaps<n, m>>>);

struct Through<level m>(Option<Box<Plain>>);

struct Plain(Through<1>);

fn main() -> u8 {
    0
}
