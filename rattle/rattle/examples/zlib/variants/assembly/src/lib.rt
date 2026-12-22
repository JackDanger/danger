// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The faster algorithm, with kernels in AVX-512.

#![total]

pub use common::Error;
use deflate::Kernels;

ghost { from Rattle.common.specs.Claims use Deflated, Inflates, deflate_bound };

pub fn deflate(data: &[u8], level: u8, out: &mut [u8]) -> usize
    requires { deflate_bound (length data.now) ≤ length out.old }
    ensures { Deflated data.now out.new result }
{
    deflate::deflate(data, level, Kernels::Avx512, out)
}

pub fn inflate(input: &[u8], out: &mut [u8]) -> Result<(usize, usize), Error>
    ensures { Inflates input.now out.new result }
{
    inflate::inflate(input, out)
}
