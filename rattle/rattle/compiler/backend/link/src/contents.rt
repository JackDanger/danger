// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the bytes of a section.

ghost { from Rattle.limits.specs.TheConstants use MAX_IMAGE_BYTES };
ghost {
  from Rattle.link.specs.Internal.Contents use
    CanWriteOut, IsContentsOf, IsDataIn, IsReady, KeepsSize, KeepsSizeIn, filler, part_of, slot_of
};
ghost { from Rattle.link.specs.Internal.Layout use HasAddress, IsSiteOf, address_in };
ghost { from Rattle.link.specs.Internal.Measure use definitions_in };
ghost { from Rattle.link.specs.Internal.Recent use Locates };
ghost { from Rattle.link.specs.Link use definitions_of, footprint };
ghost { from Rattle.link.specs.Memory use initial_bytes, pointer_entries };
ghost { from Rattle.object.specs.Code use AreInside, relocate };
ghost { from Rattle.object.specs.Rope use joined };
ghost { from RattleLemmas.Digits use to_le_bytes };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Widths use w64 };
ghost { from native.List use replicate };

use crate::layout::{Layout, Placed};
use crate::recent::Recent;
use crate::section::{PAGE_BYTES, Section, Site};
use crate::{Rope, elf};
use limits::FUNCTIONS_PER_LINK_BATCH;
use object::{Code, Contents, Definition, Object, Relocation, Run, Symbol};

/// What fills the rest of a section, and of a slot of code. It is `int3`, which traps.
pub const PADDING: u8 = 0xcc;

/// Every definition in order, cut into units of parallel work.
pub fn batches(objects: &[Object]) -> Vec<&[Definition]>
    ensures { flat_map (λ batch. batch.now) result ≡ definitions_of objects.now }
{
    let mut batches = Vec::new();
    for object in objects {
        push_object(&mut batches, object);
    }
    batches
}

fn push_object<'a>(out: &mut Vec<&'a [Definition]>, object: &'a Object)
    ensures {
        flat_map (λ batch. batch.now) out.new
        ≡ flat_map (λ batch. batch.now) out.old ++ object.now.definitions
    }
{
    for batch in object.batches() {
        push_pieces(out, batch.definitions());
    }
}

pub fn pieces<T>(items: &[T]) -> Vec<&[T]>
    ensures { flat_map (λ piece. piece.now) result ≡ items.now }
{
    let mut pieces = Vec::new();
    push_pieces(&mut pieces, items);
    pieces
}

fn push_pieces<'a, T>(out: &mut Vec<&'a [T]>, items: &'a [T])
    ensures {
        flat_map (λ batch. batch.now) out.new
        ≡ flat_map (λ batch. batch.now) out.old ++ items.now
    }
{
    let mut rest = items;
    while !rest.is_empty() {
        let (batch, after) = rest.split_at(rest.len().min(FUNCTIONS_PER_LINK_BATCH));
        out.push(batch);
        rest = after;
    }
}

pub fn joined(runs: Vec<Run>) -> Rope
    requires { length (joined runs) < 2 ^ 64 }
    ensures { result ≡ joined runs }
{
    let mut rope = Rope::new();
    rope.extend(runs);
    rope
}

pub fn of_piece(
    section: Section,
    piece: &[Placed<'_>],
    layout: &Layout<'_>,
    recent: &Recent,
) -> Vec<Run>
    requires ready { All (IsReady layout.now) piece.now }
    requires locates { Locates layout.now recent.now }
    ensures { IsContentsOf layout.now section (definitions_in piece.now) (joined result) }
{
    let mut runs = Vec::new();
    let mut out = Vec::with_capacity(size_of_piece(section, piece));
    for &item in piece {
        match with_holes(section, item.definition) {
            Some(bytes) => out = write_around(&mut runs, out, bytes, item, layout),
            None => write_part(&mut out, section, item, layout, recent),
        }
    }
    runs.push(Run::new(out, 0));
    runs
}

/// The item's bytes, if they are in this section and its slot has holes.
#[inline]
fn with_holes(section: Section, definition: &Definition) -> Option<&Rope>
    ensures { IfSome result λ it. IsDataIn section definition.now it.now }
{
    match definition.contents() {
        Contents::Constant(value) | Contents::Variable(value)
            if (value.bytes().has_holes() || value.align() > PAGE_BYTES)
                && section.holds(definition.contents()) => Some(value.bytes()),
        _ => None,
    }
}

/// Like `write_slot`, but it ends `out` before the slot, and returns a new buffer.
fn write_around(
    runs: &mut Vec<Run>,
    out: Vec<u8>,
    bytes: &Rope,
    item: Placed<'_>,
    layout: &Layout<'_>,
) -> Vec<u8>
    requires is_ready { IsReady layout.now item }
    requires has_bytes { bytes.now ≡ initial_bytes (address_in layout.now) item.definition.now }
    requires is_data { filler item.definition.now.contents ≡ 0 }
    ensures {
        joined runs.new ++ result
        ≡ (joined runs.old ++ out) ++ slot_of layout.now item.definition.now
    }
{
    let before = layout.site(item).padding as usize;
    let after = Section::slack(item.definition.contents()) as usize - before;

    runs.push(Run::new(out, before));
    runs.append(&mut bytes.clone().into_runs());
    runs.push(Run::new(Vec::new(), after));
    Vec::new()
}

/// How much of the section comes before the piece's first hole.
fn size_of_piece(section: Section, piece: &[Placed<'_>]) -> usize
    requires { All (λ it. footprint it.definition.now.contents ≤ MAX_IMAGE_BYTES) piece.now }
{
    let mut size = 0usize;
    for item in piece {
        if with_holes(section, item.definition).is_some() {
            break;
        }
        size = size.saturating_add(section.room_for(item.definition.contents()) as usize);
    }
    size
}

/// Appends whatever the item has in this section.
#[inline]
fn write_part(
    out: &mut Vec<u8>,
    section: Section,
    item: Placed<'_>,
    layout: &Layout<'_>,
    recent: &Recent,
)
    requires is_ready { IsReady layout.now item }
    requires locates { Locates layout.now recent.now }
    ensures bytes {
        out.new ≡ out.old ++ part_of layout.now section item.definition.now
    }
    ensures size { KeepsSizeIn layout.now section item.definition.now }
{
    if let Section::Pointers = section {
        write_pointers(out, item, layout, recent);
    } else if section.holds(item.definition.contents()) {
        write_slot(out, item.definition, layout.site(item), layout, recent);
    }
}

fn write_pointers(out: &mut Vec<u8>, item: Placed<'_>, layout: &Layout<'_>, recent: &Recent)
    requires is_ready { IsReady layout.now item }
    requires locates { Locates layout.now recent.now }
    ensures {
        out.new ≡ out.old
          ++ pointer_entries (address_in layout.now) item.definition.now
    }
{
    for pointer in item.definition.contents().pointers() {
        let place = beyond(layout.site(item).address, pointer.offset());
        let target = beyond(recent.address(pointer.target(), layout), pointer.addend());
        elf::write_pointer_entry(out, place, target);
    }
}

/// Only the low eight bytes of the sum are written.
#[inline]
fn beyond(address: u64, offset: u64) -> u64
    ensures { to_le_bytes w64 result ≡ to_le_bytes w64 (address + offset) }
{
    address.wrapping_add(offset)
}

fn write_slot(
    out: &mut Vec<u8>,
    definition: &Definition,
    site: Site,
    layout: &Layout<'_>,
    recent: &Recent,
)
    requires can_write { CanWriteOut layout.now definition.now }
    requires site { IsSiteOf layout.now definition.now site }
    requires locates { Locates layout.now recent.now }
    ensures bytes { out.new ≡ out.old ++ slot_of layout.now definition.now }
    ensures size { KeepsSize layout.now definition.now }
{
    let before = site.padding as usize;
    let after = Section::slack(definition.contents()) as usize - before;
    let byte = filler(definition.contents());

    fill(out, before, byte);
    write_item(out, definition, site, layout, recent);
    fill(out, after, byte);
}

/// What pads a slot. Data gets zeros, which can be a hole in the file.
#[inline]
fn filler(contents: &Contents) -> u8
    ensures { result ≡ filler contents.now }
{
    if let Contents::Code(_) = contents {
        PADDING
    } else {
        0
    }
}

fn write_item(
    out: &mut Vec<u8>,
    definition: &Definition,
    site: Site,
    layout: &Layout<'_>,
    recent: &Recent,
)
    requires can_write { CanWriteOut layout.now definition.now }
    requires site { IsSiteOf layout.now definition.now site }
    requires locates { Locates layout.now recent.now }
    ensures bytes {
        out.new ≡ out.old ++ initial_bytes (address_in layout.now) definition.now
    }
    ensures size { KeepsSize layout.now definition.now }
{
    match definition.contents() {
        Contents::Code(code) => write_code(out, code, site.address, layout, recent),
        Contents::Constant(value) | Contents::Variable(value) => value.bytes().write_to(out),
        Contents::Zeroed(size, _) | Contents::ThreadLocal(size, _) | Contents::Cache(size, _) => {
            fill(out, *size as usize, 0)
        }
    }
}

#[inline]
fn fill(out: &mut Vec<u8>, count: usize, byte: u8)
    ensures { out.new ≡ out.old ++ replicate count byte }
{
    out.reserve(count);
    out.resize(out.len() + count, byte);
}

fn write_code(out: &mut Vec<u8>, code: &Code, address: u64, layout: &Layout<'_>, recent: &Recent)
    requires targets { All (λ it. HasAddress layout.now it.target) code.now.relocations }
    requires locates { Locates layout.now recent.now }
    ensures bytes {
        out.new ≡ out.old
          ++ relocate (address_in layout.now) address code.now.relocations code.now.bytes
    }
    ensures size {
        length (relocate (address_in layout.now) address code.now.relocations code.now.bytes)
        ≡ length code.now.bytes
    }
{
    let start = out.len();
    out.extend_from_slice(code.bytes());
    patch(
        &mut out[start..],
        code.relocations(),
        address,
        layout,
        recent,
    );
}

fn patch(
    bytes: &mut [u8],
    relocations: &[Relocation<Symbol>],
    address: u64,
    layout: &Layout<'_>,
    recent: &Recent,
)
    requires inside { AreInside relocations.now (length bytes.old) }
    requires targets { All (λ it. HasAddress layout.now it.target) relocations.now }
    requires locates { Locates layout.now recent.now }
    ensures { bytes.new ≡ relocate (address_in layout.now) address relocations.now bytes.old }
{
    for relocation in relocations {
        relocation.apply(bytes, address, recent.address(relocation.target(), layout));
    }
}
