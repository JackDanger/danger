// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Huge([u8; 4398046511104], [u8; 4398046511104]);

unsafe impl Sync for Huge {}

static NOTHING: Option<Huge> = None;
