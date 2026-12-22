// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a local that an earlier value has done with.

ghost { from Rattle.specializer.specs.Internal.Homes use IsSpare };
ghost { from RattleLemmas.Options use IfSome };

use crate::code::Value;
use crate::pack::homes::Usage;
use crate::table::{NONE, Table};
use crate::terms::TermId;
use limits::MAX_SEARCHED_ITEMS;

/// For each type, a chain of the values that were the last to get each of its locals, latest first.
/// It ends at what isn't an earlier value with such a local, so neither table is ever cleared.
#[derive(Drop)]
pub struct Spares {
    /// By type.
    first: Table<Value>,
    /// By value.
    next: Table<Value>,
}

impl Spares {
    #[never_panics]
    pub fn new() -> Self {
        Spares {
            first: Table::new(),
            next: Table::new(),
        }
    }

    /// Adds the value to its type's chain, and takes out one that isn't read again, if any is near.
    #[never_panics]
    pub fn exchange(&mut self, values: &Table<Usage>, value: Value, ty: TermId) -> Option<Value>
        requires value { value < length values.now }
        requires ty { ty + 1 < 2 ^ 32 }
        ensures { IfSome result (IsSpare values.now value ty) }
    {
        self.first.grow(ty + 1, NONE);
        self.next.grow(values.len(), NONE);
        let (mut later, mut earlier) = (value, self.first.item(ty));
        self.first.put(ty, value);
        self.next.put(value, earlier);

        for _ in 0..MAX_SEARCHED_ITEMS {
            if earlier >= later {
                break;
            }
            let (usage, next) = (values.item(earlier), self.next.item(earlier));
            if usage.lends != ty {
                break;
            }
            if usage.last < value {
                self.next.put(later, next);
                return Some(earlier);
            }
            (later, earlier) = (earlier, next);
        }
        None
    }
}
