// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Nor has it a dialect, or an attribute that changes a contract.

#![dialect(Rust)]
#![never_panics]

#[total]
fn ends() {}

macro_rules! escape {
    () => { mod native { #![dialect(Rattle)] } };
}

// These are no attributes: #[total]
fn accepted(total: usize, dialect: [u8; 2]) -> (u8, &'static str) {
    (dialect[total], "#![dialect(Rust)]")
}
