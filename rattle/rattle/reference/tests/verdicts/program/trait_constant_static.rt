// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a trait's constant in a static or a pattern

trait Counted { const N: u8 = 1; }

impl Counted for u8 { const N: u8 = 2; }

static N: u8 = <u8 as Counted>::N;
