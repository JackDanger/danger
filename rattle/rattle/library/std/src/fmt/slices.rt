// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How the iterators and errors of slices and vectors are shown.

use crate::fmt::{Debug, Display, Formatter, Result};

impl<T: Debug> Debug for core::slice::Iter<'_, T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_tuple("Iter").field(&self.as_slice()).finish()
    }
}

impl<T: Debug> Debug for core::slice::IterMut<'_, T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_tuple("IterMut").field(&self.as_slice()).finish()
    }
}

impl Debug for core::slice::GetDisjointMutError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str(match *self {
            Self::IndexOutOfBounds => "IndexOutOfBounds",
            Self::OverlappingIndices => "OverlappingIndices",
        })
    }
}

impl Display for core::slice::GetDisjointMutError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message(match *self {
            Self::IndexOutOfBounds => "an index is out of bounds",
            Self::OverlappingIndices => "there were overlapping indices",
        })
    }
}

impl Debug for core::alloc::AllocError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("AllocError")
    }
}

impl Display for core::alloc::AllocError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_message("memory allocation failed")
    }
}
