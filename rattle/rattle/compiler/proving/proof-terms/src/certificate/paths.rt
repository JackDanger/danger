// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the entries on one path have, found without a walk over them.

use crate::certificate::known::Entry;
use std::collections::HashMap;

/// The numbers of the entries on the way to a point, in increasing order.
#[derive(Clone, Drop)]
pub(crate) struct Path(Vec<u32>);

impl Path {
    pub(crate) fn new() -> Self {
        Path(Vec::new())
    }

    /// It is the latest entry.
    pub(crate) fn add(&mut self, entry: Entry<'_>) {
        self.0.push(entry.number);
    }

    /// Forgets those after `last`.
    pub(crate) fn keep_to(&mut self, last: Option<Entry<'_>>) {
        let kept = match last {
            Some(last) => self.0.partition_point(|it| *it <= last.number),
            None => 0,
        };
        self.0.truncate(kept);
    }

    fn has(&self, number: u32) -> bool {
        self.0.binary_search(&number).is_ok()
    }
}

/// Values that entries on any path have, in the order of their entries.
#[derive(Drop)]
pub(crate) struct OnPaths<T>(Vec<(u32, T)>);

impl<T: Copy> OnPaths<T> {
    pub(crate) fn new() -> Self {
        OnPaths(Vec::new())
    }

    /// It goes after the others that the entry has.
    pub(crate) fn add(&mut self, entry: Entry<'_>, value: T) {
        let position = self.0.partition_point(|it| it.0 <= entry.number);
        self.0.insert(position, (entry.number, value));
    }

    pub(crate) fn first_on(&self, path: &Path) -> Option<T> {
        Some(self.0.iter().find(|it| path.has(it.0))?.1)
    }

    pub(crate) fn last_on(&self, path: &Path) -> Option<T> {
        Some(self.0.iter().rev().find(|it| path.has(it.0))?.1)
    }
}

pub(crate) fn add_under<T: Copy>(
    all: &mut HashMap<u32, OnPaths<T>>,
    key: u32,
    entry: Entry<'_>,
    value: T,
) {
    let mut values = all.remove(&key).unwrap_or(OnPaths::new());
    values.add(entry, value);
    all.insert(key, values);
}
