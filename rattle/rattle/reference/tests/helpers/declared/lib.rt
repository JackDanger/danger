// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

unsafe extern "Rattle" {
    pub type Token;

    #[total]
    pub safe fn add<level l>(a: u32, b: u32) -> u32
        requires { a + b < 100 };

    pub fn read(at: *const u32) -> u32;
}

pub fn twice(n: u32) -> u32 { add(n, n) }
