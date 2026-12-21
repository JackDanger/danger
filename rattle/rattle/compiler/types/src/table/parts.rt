// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Searching the types inside a type.

ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use table-Ty as Ty };

use crate::proved::Inference;
use crate::{Table, Ty};
use walk::{Preorder, Seen};

impl Table {
    /// Whether the type, or one inside it, passes the test.
    #[inline]
    pub fn any_part<F: Drop + Fn(Ty) -> bool>(&self, ty: Ty, test: F) -> bool
        requires has { Has self.now ty }
        requires callable { (part : Ty) → Has self.now part → F-Fn.pre test part }
    {
        let (mut walk, mut seen) = (Preorder::new(ty), Seen::new());
        while let Some(part) = walk.next() {
            if test(part) {
                return true;
            }
            if seen.is_new(part) {
                walk.enter(self.children_at(part));
            }
        }
        false
    }
}

impl Inference {
    /// Like [`Table::any_part`], and it looks inside unknowns that have been found.
    #[inline]
    pub fn any_part<F: Drop + Fn(Ty) -> bool>(&self, ty: Ty, test: F) -> bool
        requires has { Has self.now.table ty }
        requires callable { (part : Ty) → Has self.now.table part → F-Fn.pre test part }
    {
        let (mut walk, mut seen) = (Preorder::new(ty), Seen::new());
        while let Some(part) = walk.next() {
            if test(part) {
                return true;
            }
            if seen.is_new(self.resolve(part)) {
                walk.enter(self.children(part));
            }
        }
        false
    }
}
