// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Without `const_eval`, no proof's step computes these. So only one that can't vary is accepted.

static COUNT: u8 = 0;

struct Stamp<'a>(&'a mut u8);

impl Drop for Stamp<'_> {
    fn drop(&mut self) {
        *self.0 = std::process::id() as u8;
    }
}

const FIXED: (Option<u8>, u8) = (Some(1), 1 + 1);

const DROPS: (Option<u8>, u8) = (Some(1), {
    let mut stamp = 0;
    Stamp(&mut stamp);
    stamp
});

const READS: (Option<u8>, u8) = (Some(1), unsafe { *&raw const COUNT });
