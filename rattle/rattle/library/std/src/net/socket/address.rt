// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An address in the bytes that Linux takes or gives.

const ROOM: usize = 128;

#[derive(Clone, Copy)]
pub(crate) struct RawAddress {
    bytes: [u8; 128],
    /// Linux may report more than it had room to write.
    size: usize,
}

impl RawAddress {
    /// It has only its family so far.
    pub(crate) fn new(family: u8) -> RawAddress
        ensures { result.size ≡ 2 }
    {
        let mut bytes = [0; ROOM];
        bytes[0] = family;
        RawAddress { bytes, size: 2 }
    }

    pub(crate) fn push(&mut self, data: &[u8])
        requires { self.old.size + length data.now ≤ 128 }
        ensures { self.new.size ≡ self.old.size + length data.now }
    {
        let end = self.size + data.len();
        self.bytes[self.size..end].copy_from_slice(data);
        self.size = end;
    }

    pub(super) fn filled(bytes: [u8; 128], size: [u8; 4]) -> RawAddress {
        RawAddress { bytes, size: u32::from_le_bytes(size) as usize }
    }

    pub(crate) fn as_slice(&self) -> &[u8] {
        &self.bytes[..self.size.min(ROOM)]
    }

    pub(crate) fn truncate(&mut self, size: usize) {
        self.size = self.size.min(size);
    }
}
