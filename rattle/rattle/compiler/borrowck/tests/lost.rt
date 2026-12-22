// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The message for a lost value shows the value, even a temporary.

struct Link(u8);

fn look(_link: &Link) {}

fn bad_temporary(number: u8) {
    look(&Link(number));
}
