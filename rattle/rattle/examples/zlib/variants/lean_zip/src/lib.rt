// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! lean-zip's algorithm, with the same output.

#![total]

pub use common::Error;

ghost { from Rattle.common.specs.Claims use Deflated, Inflates, deflate_bound };

pub fn deflate(data: &[u8], level: u8, out: &mut [u8]) -> usize
    requires { deflate_bound (length data.now) ≤ length out.old }
    ensures { Deflated data.now out.new result }
{
    lean_deflate::deflate(data, level, out)
}

pub fn inflate(input: &[u8], out: &mut [u8]) -> Result<(usize, usize), Error>
    ensures { Inflates input.now out.new result }
{
    lean_inflate::inflate(input, out)
}
