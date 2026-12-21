// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each check read and wrote, by which the last check links a build.
//!
//! An interface doesn't change when an opaque body behind it does. So interfaces from two builds could
//! agree on every statement, while a lemma in each rests on one in the other. antt rules that out from
//! the records: each module was checked once, and each interface that was read was written earlier.

use std::collections::BTreeSet;

/// Where a check of whole folders keeps its records, in its cache.
pub(crate) const IN_CACHE: &str = "link-records";

/// How many of an interface's first bytes are records. Those change whenever anything that its check read
/// does, so a build may cut them off, if some check that leads to the last one gets them back.
pub fn records_length(interface: &[u8]) -> usize {
    lines_of(interface).map(<[u8]>::len).sum()
}

/// A record is one line of JSON.
fn lines_of(bytes: &[u8]) -> impl Iterator<Item = &[u8]> {
    let lines = bytes.split_inclusive(|&byte| byte == b'\n');
    lines.take_while(|line| line.starts_with(b"{"))
}

#[derive(Default)]
pub(crate) struct Records(BTreeSet<Vec<u8>>);

impl Records {
    /// Adds those that the bytes start with, and returns the rest.
    pub(crate) fn take_from<'a>(&mut self, bytes: &'a [u8]) -> &'a [u8] {
        let records = lines_of(bytes).map(|line| line.trim_ascii_end().to_vec());
        self.0.extend(records);
        bytes.get(records_length(bytes)..).unwrap_or_default()
    }

    pub(crate) fn to_vec(&self) -> Vec<Vec<u8>> {
        self.0.iter().cloned().collect()
    }

    /// A check hands on its own record, and all that it was given.
    pub(crate) fn encode_with(&self, own: Vec<u8>) -> Vec<u8> {
        let all = BTreeSet::from_iter(self.0.iter().chain([&own]));
        let lines = all.into_iter().flat_map(|record| [record, &b"\n"[..]]);
        Vec::from_iter(lines).concat()
    }
}
