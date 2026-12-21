// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The zlib format, defined by a slow decoder, `decode`.
//!
//! A contract can't call a function `f`, so it names `twin.f`, which the contract of `f` ties to what `f` returns.

#![total]

mod adler32;
mod bits;
mod deflate;
mod huffman;
mod parser;
mod tables;
mod zlib;

pub use zlib::{decode, stored_size};
