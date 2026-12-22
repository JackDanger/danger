// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block that is proved by hand, with clauses in `Type 1`.

pub fn keep<level l>(flag: bool) -> bool
where
    l >= 1,
    logic l
    ensures { (P : Bool → Type 0) → P flag → P result }
{
    let mut kept = false;
    'copy: {
        kept = flag;
    }
    kept
}
