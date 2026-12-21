// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a writer puts its bytes.

use core::marker::Model;

/// Bytes at the start of the caller's slice. Those that don't fit wait in `over`, since a writer may take them back.
#[derive(Drop)]
pub struct Target<'a> {
    room: &'a mut [u8],
    used: usize,
    over: Vec<u8>,
    ghost inside: { used ≤ length room.old },
    ghost full: { 0 < length over → used ≡ length room.old },
}

impl<'a> Model for Target<'a> {
    ghost Value = { specs.Filling };
    ghost Target = { λ room used over. record { last = room.new; bytes = take used room.old ++ over } };
    ghost any = { record { last = []; bytes = [] } };
}

impl<'a> Target<'a> {
    pub fn new(room: &'a mut [u8]) -> Target<'a>
        ensures { (result.last ≡ room.new) × (result.bytes ≡ []) }
    {
        Target {
            room,
            used: 0,
            over: Vec::new(),
        }
    }

    pub fn len(&self) -> usize
        ensures { result ≡ length self.now.bytes }
    {
        self.used + self.over.len()
    }

    pub fn extend(&mut self, bytes: &[u8])
        ensures { (self.new.last ≡ self.old.last) × (self.new.bytes ≡ self.old.bytes ++ bytes.now) }
    {
        let (fits, more) = bytes.split_at(bytes.len().min(self.room.len() - self.used));
        bytes::put(self.room, self.used, fits);
        self.used += fits.len();
        self.over.extend_from_slice(more);
    }

    pub fn truncate(&mut self, len: usize)
        ensures { (self.new.last ≡ self.old.last) × (self.new.bytes ≡ take len self.old.bytes) }
    {
        self.over.truncate(len.saturating_sub(self.used));
        self.used = self.used.min(len);
    }

    /// Gives the count of bytes, which may be more than fit.
    pub fn finish(self) -> usize
        ensures { specs.Holds self.last result self.bytes }
    {
        let Target {
            room: _,
            used,
            over,
        } = self;
        used + over.len()
    }
}
