// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item that the parser leaves as raw text.

ghost { from Rattle.syntax.specs.Internal.Tree use Role, Shape };

use crate::view::any::AnyNode;
use crate::view::{HasRole, Subtree, View};

/// The text of an item in a body, with the space after it.
#[derive(Clone, Copy)]
pub struct ItemText<'a> {
    raw: AnyNode<'a>,
}

impl HasRole for ItemText<'_> {
    ghost role = { Role.whole };
}

impl<'a> View<'a> for ItemText<'a> {
    ghost { from Rattle.syntax.specs.Views use item_text_of };

    ghost shape = { Shape.input };

    ghost denotes = { item_text_of };

    fn of(node: Subtree<'a>) -> Self {
        ItemText {
            raw: AnyNode::new(node),
        }
    }
}
