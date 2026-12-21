// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copying another crate's struct, whose fields in MIR don't compute.

use points::{Curve, Point};

pub fn copy<C: Curve>(point: &Option<Point<C>>) -> Option<Point<C>> {
    *point
}
