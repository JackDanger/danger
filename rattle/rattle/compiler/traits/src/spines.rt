// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Telling apart a trait's impls for one head, without matching each of them.
//!
//! A type's *spine* is its head, that of its first child, and so on. An impl is also filed by the
//! spines of its `Self` and of its trait's first argument.

use crate::impls::{key_of, key_of_spine};
use base::{ItemId, SmallVec};
use limits::MAX_SPINE_HEADS;
use types::proved::Inference;
use types::{Head, Table, Ty};

#[derive(Drop)]
pub(crate) struct Spine {
    heads: SmallVec<Head>,
    /// Whether any type could come next.
    is_open: bool,
}

impl Spine {
    pub(crate) fn open() -> Self {
        Spine {
            heads: SmallVec::new(),
            is_open: true,
        }
    }

    pub(crate) fn written(table: &Table, start: Option<&Ty>) -> Self {
        let (mut spine, mut next) = (Spine::open(), start);
        while let Some(&ty) = next {
            if !table.has(ty) || !spine.add(table.head_at(ty)) {
                return spine;
            }
            next = table.children_at(ty).first();
        }
        spine.is_open = false;
        spine
    }

    pub(crate) fn inferred(inference: &Inference, start: Option<&Ty>) -> Self {
        let (mut spine, mut next) = (Spine::open(), start);
        while let Some(&ty) = next {
            if !inference.table().has(ty) || !spine.add(inference.head(ty)) {
                return spine;
            }
            next = inference.children(ty).first();
        }
        spine.is_open = false;
        spine
    }

    /// It takes only the heads that fit nothing but themselves.
    fn add(&mut self, head: Head) -> bool {
        let is_taken = self.heads.len() < MAX_SPINE_HEADS
            && matches!(
                head,
                Head::Named(_) | Head::Reference(_) | Head::Scalar(_) | Head::Tuple | Head::Array
            );
        if is_taken {
            self.heads.push(head);
        }
        is_taken
    }

    /// An impl goes under each start of its spine, and under the whole again if that is open.
    pub(crate) fn file(&self, root: Branch, id: ItemId, entries: &mut Vec<(ItemId, ItemId)>) {
        let mut branch = root;
        for &head in self.heads.as_slice() {
            branch = branch.below(head);
            entries.push((branch.key(), id));
        }
        if self.is_open {
            entries.push((branch.below(OPEN).key(), id));
        }
    }

    /// Each impl that could fit is under one of these. There are none if the spine is empty.
    pub(crate) fn keys(&self, root: Branch) -> SmallVec<ItemId> {
        let (mut branch, mut keys) = (root, SmallVec::new());
        for &head in self.heads.as_slice() {
            keys.push(branch.below(OPEN).key());
            branch = branch.below(head);
        }
        if !keys.is_empty() {
            keys.push(branch.key());
        }
        keys
    }
}

/// No spine has these heads.
pub(crate) const OPEN: Head = Head::Parameter(0);

pub(crate) const IN_SELF: Head = Head::Never;

pub(crate) const IN_ARGUMENT: Head = Head::Dyn;

/// A trait, with a hash of some heads.
#[derive(Clone, Copy)]
pub(crate) struct Branch {
    trait_id: ItemId,
    /// Whether the first head is a function pointer's.
    is_function: bool,
    hash: u64,
}

impl Branch {
    pub(crate) fn new(trait_id: ItemId, head: Head) -> Self {
        let root = Branch {
            trait_id,
            is_function: matches!(head, Head::Function { .. }),
            hash: 0,
        };
        root.below(head)
    }

    pub(crate) fn below(self, head: Head) -> Self {
        let mixed = key_of(ItemId::from_bits(self.hash), head).to_bits();
        Branch {
            trait_id: self.trait_id,
            is_function: self.is_function,
            hash: mixed.wrapping_mul(0x9e37_79b9_7f4a_7c15),
        }
    }

    pub(crate) fn key(self) -> ItemId {
        key_of_spine(self.trait_id, self.is_function, self.hash)
    }
}
