// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt`, with the judge as its kernel. `antt-cli` has the commands.

#![forbid(unsafe_code)]

/// The process allocator: mimalloc, measured against glibc's on bench/,
/// built so that it does not ask the kernel for transparent huge pages
/// (asking made run time depend on the node's memory
/// fragmentation by an order of magnitude). A property of this binary, not of the kernel, which
/// allocates through whatever its host installs.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() -> std::process::ExitCode {
    antt_cli::run(None)
}
