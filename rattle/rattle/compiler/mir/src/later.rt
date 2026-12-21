// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::{Arm, Body, List};

/// Bodies that a walk has yet to start: those of the arms, and then the last.
#[derive(Drop)]
pub(crate) struct Later<'a, T> {
    pub(crate) arms: List<'a, Arm<'a>>,
    pub(crate) last: Body<'a>,
    pub(crate) tag: T,
}
