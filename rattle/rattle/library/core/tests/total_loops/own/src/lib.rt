// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total function runs the iterator of another crate's container.
#![total]

use short::Short;

pub fn are_small(bytes: Short<'_>) -> bool {
    bytes.into_iter().all(|byte| *byte < 9)
}
