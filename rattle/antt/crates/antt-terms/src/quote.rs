// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::syntax::MetaId;

/// What a reading that stops gives for a value that it leaves out: a metavariable, which no door takes.
pub const LEFT_OUT: MetaId = MetaId(u32::MAX);
