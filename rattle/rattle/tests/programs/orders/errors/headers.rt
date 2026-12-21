// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use sorted::{Key, Point};

struct Plain;

impl Plain as Inherent {}

impl Drop for Plain as Quietly {
    fn drop(&mut self);
}

trait Empty {}

impl Empty for Point as Shared {}

impl Key for u8 as Shared {
    fn key(&self) -> u8 {
        0
    }
}
