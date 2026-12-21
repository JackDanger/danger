// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much stack the runtime needs. `assembly/src/Reserve.antt` explains the terms.

ghost { use RattleTableAssembly.Reserve as spec };

/// How much room has to lie below each stack's limit.
pub fn stack_reserve() -> u32
    ensures { result ≡ spec.stack_reserve }
{
    4112
}
