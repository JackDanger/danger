// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two calls that take a header keep to the limit in `specs/Allows.antt`.

use std::os::linux;

#[unconfined]
pub fn relabel(directory: u32) -> isize {
    linux::setxattrat(directory, &[b'a', 0], 0, &[b'b', 0], &[1], 0);
    linux::getxattrat(directory, &[b'a', 0], 0, &[b'b', 0], &mut [0])
}
