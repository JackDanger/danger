// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes an object's listing.

ghost { from Rattle.encoding.specs.Paged use HasAdded, HasNamed };
ghost { from Rattle.object.specs.Directory use Describes, IsListing };
ghost { from Rattle.object.specs.File use last };
ghost { use Rattle.object.specs.Listing as spec };
ghost { from Rattle.object.specs.Stored use places };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Options use IfSome, OnSome };
ghost { from RattleLemmas.Quantifiers use AllZip };
ghost { from RattleLemmas.Results use IfOk };
ghost { from std.List use map };

use super::waiting::{static_in, waiting_in};
use super::{Import, Parts, Place, Waiting, Words};
use crate::directory::{Description, Entry, describe};
use crate::file::{encode_groups, groups_in, split_last};
use crate::{BlockTooLarge, Declaration, Group, Object};
use base::{IdVec, ItemId, ItemIndex};
use encoding::paged::Writer;
use pool::Pool;

#[derive(Drop)]
struct Listing {
    pages: Writer,
    loose: Vec<u32>,
    marked: Vec<Words>,
}

impl Object {
    /// The chunks of [`Object::to_chunks`], and then the listing. It marks the statics of these items.
    #[partial]
    pub fn to_file(&self, marked: &ItemIndex, pool: &Pool) -> Result<Vec<Vec<u8>>, BlockTooLarge>
        ensures {
            IfOk result λ chunks.
              spec.IsFileOf self.now marked.now (flat_map (λ list. list) chunks)
        }
    {
        let groups = groups_in(self.batches());
        let blocks = encode_groups(groups.as_slice(), pool);
        let descriptions = describe_all(groups.as_slice(), pool);
        let Some(places) = places_of(blocks.as_slice()) else {
            return Err(BlockTooLarge);
        };
        let Some(listing) = Listing::of(places.as_slice(), descriptions.as_slice(), marked) else {
            return Err(BlockTooLarge);
        };

        let mut chunks = self.with_index(blocks)?;
        let (front, waiting) = (total_len(chunks.as_slice()), waiting_in(&descriptions));
        let Some(mut rest) = listing.finish(front, waiting, self.imports()) else {
            return Err(BlockTooLarge);
        };
        chunks.append(&mut rest);
        Ok(chunks)
    }
}

#[partial]
fn describe_all(groups: &[Group<'_>], pool: &Pool) -> Vec<Description>
    ensures {
        AllZip IsListing
          (map spec.listed result)
          (map (λ group. group.definitions.now) groups.now)
    }
{
    pool.map(
        groups,
        |group: &Group<'_>| -> Description
            ensures { Describes result.entry result.targets group.now.definitions.now }
        { describe(group) },
    )
}

fn places_of(blocks: &[Vec<u8>]) -> Option<Vec<Place>>
    ensures {
        IfSome result λ found. found ≡ places 0 (map length blocks.now) (flat_map (last 8) blocks.now)
    }
{
    let (mut found, mut start) = (Vec::with_capacity(blocks.len()), 0u64);
    for block in blocks {
        let (checksum, _) = split_last(block, 8).1.split_first_chunk::<8>()?;
        let (len, checksum) = (block.len() as u64, *checksum);
        found.push(Place {
            start,
            len,
            checksum,
        });
        start = start.checked_add(len)?;
    }
    Some(found)
}

fn total_len(chunks: &[Vec<u8>]) -> usize
    ensures { result < 2 ^ 64 - 1 → result ≡ length (flat_map (λ list. list) chunks.now) }
{
    let mut len = 0usize;
    for chunk in chunks {
        len = len.saturating_add(chunk.len());
    }
    len
}

impl Listing {
    fn of(places: &[Place], descriptions: &[Description], marked: &ItemIndex) -> Option<Self>
        ensures {
            IfSome result λ it.
              AllZip
                (spec.Lists (HasAdded it.pages) (HasNamed it.pages) it.loose)
                places.now
                (map spec.listed descriptions.now)
              × (spec.places_of it.marked
                  ≡ spec.marked_among marked.now places.now (map spec.listed descriptions.now))
        }
    {
        if places.len() != descriptions.len() {
            return None;
        }
        let mut listing = Listing {
            pages: Writer::new(),
            loose: Vec::new(),
            marked: Vec::new(),
        };
        let mut words = Vec::new();
        for index in 0..places.len() {
            listing.add(&places[index], &descriptions[index], marked, &mut words)?;
        }
        Some(listing)
    }

    fn add(
        &mut self,
        place: &Place,
        it: &Description,
        marked: &ItemIndex,
        words: &mut Vec<u64>,
    ) -> Option<()>
        ensures adds {
            OnSome result (
              spec.Lists (HasAdded self.new.pages) (HasNamed self.new.pages) self.new.loose
                place.now (spec.listed it.now))
        }
        ensures keeps {
            OnSome result (spec.Grows self.old.pages self.old.loose self.new.pages self.new.loose)
        }
        ensures marks {
            OnSome result (
              spec.places_of self.new.marked
              ≡ spec.places_of self.old.marked
                ++ spec.marked_among marked.now [ place.now ] [ spec.listed it.now ])
        }
    {
        let (start, (len, checksum)) = place.words();
        if is_marked(it, marked) {
            self.marked.push((start, (len, checksum)));
        }
        words.clear();
        words.push(start);
        words.push(len);
        words.push(checksum);
        add_bits(&it.targets, words);
        let at = self.pages.add(words)?;
        self.name(at, &it.entry);
        Some(())
    }

    fn name(&mut self, at: u32, entry: &Entry)
        ensures names { spec.IsFound (HasNamed self.new.pages) self.new.loose at entry.now }
        ensures keeps { spec.Grows self.old.pages self.old.loose self.new.pages self.new.loose }
        ensures marks { self.new.marked ≡ self.old.marked }
    {
        match entry.item {
            Some(id) => self
                .pages
                .name(id.to_bits(), at, entry.kinds.bits, entry.sum),
            None => self.loose.push(at),
        }
    }

    /// It fails if the listing takes 4 GiB or more.
    fn finish(
        self,
        front: usize,
        waiting: Vec<Waiting>,
        imports: &[Declaration],
    ) -> Option<Vec<Vec<u8>>>
        ensures {
            IfSome result λ chunks.
              (front < 2 ^ 64 - 1)
              × spec.Finishes self.pages self.loose self.marked waiting front imports.now
                  (flat_map (λ list. list) chunks)
        }
    {
        let Listing {
            pages,
            loose,
            marked,
        } = self;
        let (declared, imports) = declare_all(imports)?;
        half(pages.row_count())?;
        let (pages, finder) = pages.finish(true);
        let lengths = (exact(front)?, half(declared.len())?);
        let last = (IdVec::from_vec(waiting), IdVec::from_vec(imports));
        let lists = (IdVec::from_vec(loose), (IdVec::from_vec(marked), last));
        let parts: Parts = (finder, (lists, lengths));
        let head = encoding::to_bytes(&parts);

        let whole = declared
            .len()
            .checked_add(pages.len())?
            .checked_add(head.len())?;
        let footer = footer_of(half(head.len())?, half(whole)?);
        Some(vec![declared, pages, head, footer])
    }
}

/// A sum that reached the largest number may have been cut there.
fn exact(len: usize) -> Option<u64>
    ensures { IfSome result λ it. (it ≡ len) × (len < 2 ^ 64 - 1) }
{
    if len < usize::MAX {
        Some(len as u64)
    } else {
        None
    }
}

fn half(len: usize) -> Option<u32>
    ensures { IfSome result λ it. (it ≡ len) × (len < 2 ^ 32) }
{
    u32::try_from(len).ok()
}

fn footer_of(read: u32, whole: u32) -> Vec<u8>
    ensures { (length result ≡ 24) × (spec.lengths_in result ≡ Some (read, whole)) }
{
    let mut footer = encoding::to_bytes(&read);
    footer.append(&mut encoding::to_bytes(&whole));
    footer
}

fn declare_all(imports: &[Declaration]) -> Option<(Vec<u8>, Vec<Import>)>
    ensures { IfSome result λ it. AllZip (spec.IsImport it.0) it.1 imports.now }
{
    let (mut bytes, mut rows) = (Vec::new(), Vec::with_capacity(imports.len()));
    for import in imports {
        let start = half(bytes.len())?;
        bytes.append(&mut encoding::to_payload(import));
        rows.push(Import {
            symbol: import.symbol(),
            sum: import.sum(),
            start,
            end: half(bytes.len())?,
        });
    }
    Some((bytes, rows))
}

fn add_bits(ids: &[ItemId], out: &mut Vec<u64>)
    ensures { out.new ≡ out.old ++ ids.now }
{
    for id in ids {
        out.push(id.to_bits());
    }
}

fn is_marked(it: &Description, marked: &ItemIndex) -> bool
    ensures { result ≡ spec.is_marked marked.now it.now.entry }
{
    match static_in(it) {
        Some(id) => marked.get(id).is_some(),
        None => false,
    }
}
