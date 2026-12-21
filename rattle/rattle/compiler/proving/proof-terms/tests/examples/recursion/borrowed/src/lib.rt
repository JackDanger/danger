// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total recursion whose generics are lifetimes, constants, or types with no methods.

#![total]

#[derive(Clone, Copy)]
pub struct Reader<'a>(&'a bool);

impl<'a> Reader<'a> {
    pub fn same(self, again: bool) -> bool {
        if again { self.same(false) } else { *self.0 }
    }

    pub fn shorter(self, again: bool) -> bool {
        let local = true;
        if again { Reader(&local).shorter(false) } else { *self.0 }
    }
}

pub fn at_two<const N: usize>(again: bool) -> usize {
    if again { at_two::<2>(false) } else { N }
}
