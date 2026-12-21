// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

struct Level(u8);

trait Limited {
    const MOST: Level;
}

impl Limited for u8 {
    const MOST: Level = { assert!(1 > 2); Level(0) };
}
