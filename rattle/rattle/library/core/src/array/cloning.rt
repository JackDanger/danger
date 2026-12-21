// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cloning an array an element at a time.

use crate::slice::slots::put_clones;
use crate::slot::{clone_from, empty_array, take_array};

/// A shorter array isn't worth a call.
const LEAST_CALLED: usize = 16;

pub(crate) fn clone_each<T: Clone, const N: usize>(items: &[T; N]) -> [T; N]
    ensures { specs.clone.AreClones T-Clone.is_clone items.now result }
{
    let mut slots = empty_array::<T, N>();
    if N < LEAST_CALLED {
        put_clones(&mut slots, items)
    } else {
        clone_from(&mut slots, items)
    }
    take_array(&mut slots)
}
