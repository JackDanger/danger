// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The wire between an elaborator and the kernel (`docs/kernel/wire.md` has the bytes). [`client`] is the elaborator's end, [`two`] joins two of them, and [`parts`] reads
//! what the elaborator's core has written.

pub mod client;
pub mod parts;
mod read;
pub mod two;
mod write;

pub use read::{FIRST_BLANK, open_nodes, task_nodes};
pub use write::{as_held, data_part, nodes_of};

use crate::hashed::Map;
pub use antt_bytes::wire::{Bytes, Door, Kernel, part, put};
use antt_terms::globals::ItemRef;
use antt_terms::native::NativeSet;
use antt_terms::store::{Limits, Resource};
use antt_terms::syntax::{DataId, DefId, RecordId};

/// Opens a kernel for a session with these limits and extensions.
pub type Maker = fn(Limits, NativeSet) -> Box<dyn Kernel>;

/// The limits by their numbers on the wire.
const LIMITS: [Resource; 8] = [
    Resource::StoreBytes,
    Resource::Stack,
    Resource::Steps,
    Resource::Toil,
    Resource::Body,
    Resource::Rows,
    Resource::Ids,
    Resource::Memory,
];

pub fn number(item: ItemRef) -> (u8, u32) {
    match item {
        ItemRef::Def(d) => (0, d.0),
        ItemRef::Data(x) => (1, x.0),
        ItemRef::Record(r) => (2, r.0),
    }
}

pub fn numbered(table: u8, id: u32) -> ItemRef {
    match table {
        0 => ItemRef::Def(DefId(id)),
        1 => ItemRef::Data(DataId(id)),
        _ => ItemRef::Record(RecordId(id)),
    }
}
