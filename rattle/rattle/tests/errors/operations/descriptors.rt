// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::os::linux;

fn closes_or_replaces() {
    linux::close(1);
    linux::dup2(2, 1);
    linux::dup3(2, 1, 0);
}

fn only_adds() {
    linux::dup(1);
}
