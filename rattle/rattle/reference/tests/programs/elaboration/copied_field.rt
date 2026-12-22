// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 7

struct G { p: *mut u8 }

impl G { fn open(self) { let Self { p: _ } = self; } }

impl Drop for G { fn drop(&mut self) { unsafe { *self.p = 7; } } }

fn main() -> u8 { let mut n = 0u8; G { p: &raw mut n }.open(); n }
