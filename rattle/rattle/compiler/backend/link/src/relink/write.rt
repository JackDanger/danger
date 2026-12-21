// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes definitions into their slots, and gives up on any reference that a whole link would refuse.

use super::changes::Linked;
use super::image::{Image, Slot};
use crate::elf;
use limits::SPARE_DATA_BYTES;
use object::{Code, Contents, Data, Definition, Pointer, Symbol};

/// Everything that they refer to has its slot by now.
pub fn definitions(all: &[&Definition], linked: &[Linked], image: &mut Image) -> Option<()> {
    for it in all {
        definition(*it, linked, image)?;
    }
    Some(())
}

fn definition(it: &Definition, linked: &[Linked], image: &mut Image) -> Option<()> {
    let slot = image.slot(it.symbol())?;
    let bytes = bytes_of(it.contents(), slot, linked, image)?;
    let entries = pointer_entries(it.contents().pointers(), slot, linked, image)?;

    image.patch(slot.body.start, bytes);
    image.write_pointers(slot.pointers, entries);
    image.list(it, slot)
}

fn bytes_of(contents: &Contents, slot: Slot, linked: &[Linked], image: &Image) -> Option<Vec<u8>> {
    match contents {
        Contents::Code(code) => relocated(code, slot, linked, image),
        Contents::Constant(value) | Contents::Variable(value) => written_out(value),
        Contents::Zeroed(..) | Contents::ThreadLocal(..) | Contents::Cache(..) => Some(Vec::new()),
    }
}

/// A larger one may be mostly zeros, which a whole link doesn't have to write.
fn written_out(value: &Data) -> Option<Vec<u8>> {
    if value.bytes().len() <= SPARE_DATA_BYTES {
        Some(value.bytes().to_vec())
    } else {
        None
    }
}

fn relocated(code: &Code, slot: Slot, linked: &[Linked], image: &Image) -> Option<Vec<u8>> {
    let mut bytes = code.bytes().to_vec();
    for relocation in code.relocations() {
        let target = address(slot.object, relocation.target(), linked, image)?;
        relocation.apply(bytes.as_mut_slice(), slot.body.start, target);
    }
    Some(bytes)
}

fn pointer_entries(
    pointers: &[Pointer],
    slot: Slot,
    linked: &[Linked],
    image: &Image,
) -> Option<Vec<u8>> {
    let mut entries = Vec::new();
    for it in pointers {
        let target = address(slot.object, it.target(), linked, image)?.wrapping_add(it.addend());
        elf::write_pointer_entry(
            &mut entries,
            slot.body.start.wrapping_add(it.offset()),
            target,
        );
    }
    Some(entries)
}

/// The address of a target, if this object may use it.
fn address(object: usize, target: Symbol, linked: &[Linked], image: &Image) -> Option<u64> {
    let Some(slot) = image.slot(target) else {
        return image.marker(target);
    };

    let is_known = slot.object == object
        || matches!(target, Symbol::Runtime(_))
        || linked.get(object)?.imports.has(target);
    if is_known { Some(slot.address) } else { None }
}
