// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use a::{Recent, Ring};

fn wrong_capacity() -> Ring<&'static str, 4> {
    Recent::new()
}

fn only_equality<T: Eq>(ring: &Ring<T, 3>) {
    ring.max();
}

fn outlives(ring: &mut Recent<'static>, text: &str) {
    ring.push(text);
}
