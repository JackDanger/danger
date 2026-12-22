// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Such an impl is no witness, so no proof would compare it with its trait.

#![dialect(Rust)]

trait Halved {
    fn half(&self) -> usize
        ensures { result ≤ 8 };
}

impl Halved for [u16] {
    fn half(&self) -> usize {
        self.len() / 2
    }
}

trait Rated {
    ghost stars: { ℕ };

    fn shown(&self) -> bool;
}

impl Rated for str {
    fn shown(&self) -> bool {
        true
    }
}
