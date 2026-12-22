// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps that each guard of a `dyn` takes.

use crate::intrinsics;
use super::tail::{RefTail, field_from};
use super::{MutDyn, RefDyn};

impl<'a, #[may_dangle] D, #[may_dangle] C> RefTail<'a, D, C> {
    /// The cell's value, which follows a field of type `H`.
    #[inline]
    pub unsafe fn value_after<H>(self) -> RefDyn<'a, D>
        spec rows { specs.tail.Only (specs.dyn_guard.finds_object H-name self-source.name result-source.name) }
    {
        let RefTail { data, table } = self;
        let before = intrinsics::size_of::<H>();
        RefDyn {
            data: unsafe { field_from(table, intrinsics::retype(data), before) },
            table,
        }
    }
}

impl<'a, #[may_dangle] D> MutDyn<'a, D> {
    /// For a guard that keeps its unique reference in a shared one's form.
    #[inline]
    pub unsafe fn from_ref(object: RefDyn<'a, D>) -> MutDyn<'a, D>
        spec rows { specs.tail.Only (specs.dyn_guard.keeps_words object-source.name result-source.name) }
    {
        MutDyn {
            data: object.data,
            table: object.table,
        }
    }
}
