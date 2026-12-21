// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An id that needs no bound, for a trait such as `Error` whose impls may be generic.

use super::spelling::Identity;
use crate::intrinsics;

/// The compiler finds its impl only for a struct or an enum that has no type parameter.
#[lang = "not_generic"]
pub unsafe trait NotGeneric {}

unsafe impl<T> NotGeneric for T {}

/// The id of a type as MIR has it. So `Wrap<char>` and `Wrap<u32>` share one, and lifetimes don't count.
#[derive(Clone, Copy)]
pub struct Outline {
    table: *mut (),
}

// No type with a function pointer is `Spelled`, so this doesn't overlap the other impl.
impl<T> Identity for (T, fn()) {}

#[inline]
fn table<T>() -> *mut () {
    intrinsics::raw_table_of::<(T, fn())>()
}

impl Outline {
    #[inline]
    pub fn of<T>() -> Outline {
        Outline { table: table::<T>() }
    }
}

mod unproved {
    use super::{NotGeneric, Outline, table};
    use crate::intrinsics::{is_same, retype};

    impl Outline {
        #[inline]
        pub fn is<T: NotGeneric>(self) -> bool {
            unsafe { is_same(retype(self.table), retype(table::<T>())) }
        }
    }
}
