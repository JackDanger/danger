// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! This is apart from the handles, since their specs depend on it.

ghost { from Rattle.syntax.specs.Internal.Spans use AreNested };

use crate::tree::Node;
use crate::view::{TreeText, TreeTokens};

/// A parsed text. Its root is the last node.
#[derive(Drop)]
pub(crate) struct Tree<'a> {
    pub(super) text: TreeText<'a>,
    pub(super) tokens: TreeTokens<'a>,
    pub(super) nodes: Vec<Node>,
    ghost is_nested: { AreNested nodes },
}
