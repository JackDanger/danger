// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A header keeps a built-in witness of `Drop` as the solver finds it, and MIR has the library's impl.

use super::TraitRef;
use crate::{Access, Head, LangItem, tuple_drop};
use base::ItemId;
use limits::MAX_BUILT_IN_PARTS;

impl<'a> TraitRef<'a> {
    /// The impl that `lower` picks for a built-in witness of this trait, and that impl's arguments.
    /// `parts` are the witness's. The first is a type, which has this head and these children.
    pub fn library_impl<V: Clone + Drop>(
        self,
        parts: &[V],
        head: Head,
        children: &[V],
    ) -> Option<(ItemId, Vec<V>)> {
        let [ty, witnesses @ ..] = parts else {
            return None;
        };
        if self.item().lang() != Some(LangItem::Drop) {
            return None;
        }

        let (items, ops) = (self.item().items(), ItemId::root("core").child("ops"));
        let found = match head {
            Head::Reference(Access::Unique) => items.lang(LangItem::DropForMut)?,
            Head::Reference(Access::Pinned) => items.find(ops.child("impl-Drop-for-a-pin-mut-T"))?,
            Head::Tuple if children.len() > MAX_BUILT_IN_PARTS as usize => return None,
            Head::Tuple => items.find(tuple_drop(children.len()))?,
            Head::Array => items.find(ops.child("impl-Drop-for-T-N"))?,
            _ if is_always_copy(head) || !witnesses.is_empty() => {
                return Some((items.lang(LangItem::DropForCopy)?.id(), vec![ty.clone()]));
            }
            _ => return None,
        };
        let mut arguments = children.to_vec();
        arguments.extend_from_slice(witnesses);
        Some((found.id(), arguments))
    }
}

fn is_always_copy(head: Head) -> bool {
    matches!(
        head,
        Head::Scalar(_)
            | Head::Never
            | Head::Pointer { .. }
            | Head::Function { .. }
            | Head::Reference(Access::Shared)
    )
}
