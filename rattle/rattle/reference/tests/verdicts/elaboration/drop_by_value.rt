// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: `drop` takes `&mut self`

struct Guard;

impl Drop for Guard { fn drop(self) { core::mem::forget(self) } }
