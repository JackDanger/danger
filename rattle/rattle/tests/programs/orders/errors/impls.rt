// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Top {}

trait Middle: Top {}

trait Bottom: Middle {}

impl Top for u8 {}

impl Middle for u8 {}

impl Top for u8 as Twice {}

impl Top for u8 as Twice {}

impl Top for u8 as Skipping {}

impl Bottom for u8 as Skipping {}
