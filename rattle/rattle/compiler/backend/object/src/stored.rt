// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An object of which only the listing has been read.
//!
//! After what `file` writes come the imports once more, pages with a record for each block, a part that
//! finds all those, and two lengths.

ghost { from Rattle.encoding.specs.File use read_file };
ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.encoding.specs.Words use words_of };
ghost { from Rattle.object.specs.File use all_but_last };
ghost { from Rattle.object.specs.Formats.Batch use format as format_of_Batch };
ghost { from Rattle.object.specs.Formats.StoredImport use format as format_of_Import };
ghost { use Rattle.object.specs.Listing as spec };
ghost { from Rattle.object.specs.Stored use IsPartOf, IsWithin, read_block, read_if_sum };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from std.List use map };
ghost { from std.Option use map as option_map };

mod listing;
mod waiting;

use crate::file::{decode, decode_block, split_last};
use crate::{Declaration, Definition, Object, Symbol};
use base::{IdVec, ItemId};
use encoding::paged::{self, Finder};
use encoding::{DecodeError, Decoder, Encode, Encoder};
pub use waiting::needs_of_declaration;
use std::sync::Arc;

/// The length of the part that is always read, and of the whole listing. Each has its checksum.
pub const FOOTER_BYTES: usize = 24;

type List<T> = IdVec<(), T>;

/// A declaration of a copy, and the other items that it names.
pub type Waiting = (ItemId, List<ItemId>);

/// A block's start, length and checksum.
type Words = (u64, (u64, u64));

type Lists = (List<u32>, (List<Words>, (List<Waiting>, List<Import>)));

type Parts = (paged::Stored, (Lists, (u64, u32)));

#[derive(Drop)]
pub struct StoredObject {
    /// A row's bits are its block's kinds, and its extra word is the sum.
    finder: Finder,
    /// The records of the blocks that belong to no item.
    loose: List<u32>,
    /// The places of the blocks that the writer marked.
    marked: List<Words>,
    waiting: List<Waiting>,
    imports: List<Import>,
    /// The length of what is before the listing.
    front: u64,
    /// The length of the imports.
    declared: u32,
}

/// Where a block is among the others, and its checksum.
#[derive(Clone, Copy)]
pub struct Place {
    start: u64,
    len: u64,
    checksum: [u8; 8],
}

/// An import that hasn't been read. Its bytes are counted from the start of the listing.
#[derive(Clone, Copy)]
pub struct Import {
    pub symbol: Symbol,
    pub sum: u64,
    pub start: u32,
    pub end: u32,
}

/// The file without its listing.
pub fn without_listing(file: &[u8]) -> Option<&[u8]>
    ensures { option_map (λ it. it.now) result ≡ spec.without_listing file.now }
{
    let (rest, footer) = split_last(file, FOOTER_BYTES);
    let (_, whole) = StoredObject::lengths_in(footer)?;
    let front = rest.len().checked_sub(whole as usize)?;
    Some(rest.split_at(front).0)
}

impl StoredObject {
    /// Those that the last `FOOTER_BYTES` of the file have.
    pub fn lengths_in(footer: &[u8]) -> Option<(u32, u32)>
        ensures { result ≡ spec.lengths_in footer.now }
    {
        let (read, whole) = split_last(footer, FOOTER_BYTES / 2);
        Some((decode::<u32>(read)?, decode::<u32>(whole)?))
    }

    pub fn from_vec(bytes: Vec<u8>) -> Option<Self>
        ensures {
            IfSome result λ it. option_map spec.stored_of (read_file spec.format bytes) ≡ Some it
        }
    {
        let parts = encoding::from_shared_bytes::<Parts>(&Arc::new(bytes), 0).ok()?;
        let (finder, ((loose, (marked, (waiting, imports))), (front, declared))) = parts;
        Some(StoredObject {
            finder: Finder::new(finder)?,
            loose,
            marked,
            waiting,
            imports,
            front,
            declared,
        })
    }

    /// How far after the start of the blocks the listing starts.
    pub fn front(&self) -> u64
        ensures { result ≡ self.now.front }
    {
        self.front
    }

    /// How far after the start of the listing the pages start.
    pub fn declared(&self) -> u64
        ensures { result ≡ self.now.declared }
    {
        self.declared as u64
    }

    pub fn finder(&self) -> &Finder
        ensures { result.now ≡ self.now.finder }
    {
        &self.finder
    }

    pub fn loose(&self) -> &[paged::Place]
        ensures { result.now ≡ self.now.loose }
    {
        self.loose.as_slice()
    }

    pub fn marked(&self) -> Vec<Place>
        ensures { result ≡ map spec.place_of self.now.marked }
    {
        let mut places = Vec::new();
        for it in self.marked.as_slice() {
            places.push(Place::new(*it));
        }
        places
    }

    pub fn waiting(&self) -> &[Waiting]
        ensures { result.now ≡ self.now.waiting }
    {
        self.waiting.as_slice()
    }

    pub fn imports(&self) -> &[Import]
        ensures { result.now ≡ self.now.imports }
    {
        self.imports.as_slice()
    }
}

impl Encode for Import {
    ghost format = { format_of_Import };

    fn encode(&self, out: &mut Encoder) {
        self.symbol.encode(out);
        self.sum.encode(out);
        self.start.encode(out);
        self.end.encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let symbol = Symbol::decode(input)?;
        let sum = u64::decode(input)?;
        let start = u32::decode(input)?;
        let end = u32::decode(input)?;
        Ok(Import {
            symbol,
            sum,
            start,
            end,
        })
    }
}

impl Import {
    /// `bytes` are those from the offset `from` on. It fails if they lack the import, or have another.
    pub fn load(&self, bytes: &[u8], from: u32) -> Option<Declaration>
        ensures reads {
            (declared : List ℕ) (it : _)
            → spec.IsImport declared self.now it
            → IsPartOf declared from bytes.now
            → (from ≤ self.now.start) × (self.now.end ≤ from + length bytes.now)
            → result ≡ Some it
        }
        ensures checks { IfSome result (spec.Agrees self.now) }
    {
        let (_, rest) = bytes.split_at_checked(self.start.checked_sub(from)? as usize)?;
        let (own, _) = rest.split_at_checked(self.end.checked_sub(self.start)? as usize)?;
        let found = encoding::from_payload::<Declaration>(own).ok()?;
        if found.symbol().key() == self.symbol.key() && found.sum() == self.sum {
            Some(found)
        } else {
            None
        }
    }
}

impl Place {
    /// A record starts with its block's place. The items that the block refers to follow.
    #[inline]
    pub fn at_start(record: &[[u8; 8]]) -> Option<(Place, &[[u8; 8]])>
        ensures {
            option_map (λ it. (it.0, words_of it.1.now)) result ≡ spec.read_record (words_of record.now)
        }
    {
        let (start, rest) = record.split_first()?;
        let (len, rest) = rest.split_first()?;
        let (checksum, targets) = rest.split_first()?;
        let (start, len) = (u64::from_le_bytes(*start), u64::from_le_bytes(*len));
        Some((
            Place::new((start, (len, u64::from_le_bytes(*checksum)))),
            targets,
        ))
    }

    #[inline]
    fn new(words: Words) -> Place
        ensures { result ≡ spec.place_of words }
    {
        let (start, (len, checksum)) = words;
        Place {
            start,
            len,
            checksum: checksum.to_le_bytes(),
        }
    }

    fn words(&self) -> Words
        ensures { spec.place_of result ≡ self.now }
    {
        (self.start, (self.len, u64::from_le_bytes(self.checksum)))
    }

    #[inline]
    pub fn start(&self) -> u64
        ensures { result ≡ self.now.start }
    {
        self.start
    }

    #[inline]
    pub fn end(&self) -> u64 {
        self.start.saturating_add(self.len)
    }

    /// `bytes` are those of the blocks from the offset `from` on. It fails if they lack some of
    /// this block, or if it is damaged.
    pub fn load(&self, bytes: &[u8], from: u64) -> Option<Vec<Definition>>
        ensures reads {
            (blocks : List ℕ)
            → IsPartOf blocks from bytes.now
            → IsWithin self.now from bytes.now
            → result ≡ read_block format_of_Batch blocks self.now
        }
        ensures within { IsSome result → IsWithin self.now from bytes.now }
    {
        self.read(self.bytes_in(bytes, from)?)
    }

    fn bytes_in<'a>(&self, bytes: &'a [u8], from: u64) -> Option<&'a [u8]>
        ensures within { IsSome result ↔ IsWithin self.now from bytes.now }
        ensures value {
            IfSome result λ it. it.now ≡ take self.now.len (drop (self.now.start - from) bytes.now)
        }
    {
        let skipped = self.start.checked_sub(from)?;
        let (_, rest) = bytes.split_at_checked(skipped as usize)?;
        let (block, _) = rest.split_at_checked(self.len as usize)?;
        Some(block)
    }

    fn read(&self, block: &[u8]) -> Option<Vec<Definition>>
        ensures {
            result
            ≡ read_if_sum format_of_Batch self.now.checksum block.now
        }
    {
        if split_last(block, 8).1 != self.checksum {
            return None;
        }
        decode_block(block)
    }
}

/// An object as a link sees it before choosing what to keep.
#[derive(Clone, Copy)]
pub enum Linkable<'a> {
    Loaded(&'a Object),
    Stored(&'a StoredObject),
}
