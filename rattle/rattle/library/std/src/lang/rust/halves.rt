// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Searching a queue's two slices. This file is in the dialect, so that they are searched by its equality.

#![dialect(Rust)]

use crate::collections::VecDeque;

impl<T> VecDeque<T> {
    #[partial]
    #[never_panics]
    pub fn contains(&self, value: &T) -> bool
    where
        T: PartialEq,
    {
        let (front, back) = self.as_slices();
        front.contains(value) || back.contains(value)
    }
}
