// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has been worked out about terms.

use super::TermId;
use mir::Ty;

#[derive(Clone, Copy)]
pub struct Size {
    pub bytes: u64,
    pub align: u64,
    /// Whether finding a value's variant reads any of its bytes.
    pub has_tag: bool,
}

#[derive(Clone, Copy)]
pub enum Fact {
    /// A witness, a part's index, how long a chain of parts may lie behind it, and the part.
    Part(TermId, u32, u32, Option<TermId>),
    Size(TermId, Size),
    /// A type, a variant, a field's index, and the field's type.
    Field(TermId, u32, u32, Ty),
}
