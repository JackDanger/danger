// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::intrinsics;

/// Ends the program at once. A contract counts this as a panic.
pub const fn abort() -> !
    ensures { ⊥ }
    panics_only_if { ⊤ }
{
    intrinsics::abort()
}
