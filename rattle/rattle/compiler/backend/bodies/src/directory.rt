// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where each item lies in the file of some `Bodies`, so that a build reads only those it reaches.
//!
//! The file has the bodies, the pages, this directory and its lengths. Nothing is proved of it, but
//! what it leads to is decoded and checked like a whole file's items.

mod choice;

pub use choice::Choice;
use crate::bodies::{Bodies, Visible};
use crate::reached::add_needed;
use crate::stored::StoredBodies;
use base::ItemId;
use encoding::paged::{Finder, Stored, Writer};
use encoding::{Compact, SharedBytes};
use std::sync::Arc;

/// The directory's length, and then its length with its pages. Each has its checksum.
pub const FOOTER_BYTES: usize = 2 * LENGTH_BYTES;

const LENGTH_BYTES: usize = 12;

const CHECKSUM_BYTES: u64 = 8;

/// A place is a start, plus its length times this.
const SPLIT: u64 = 0x1_0000_0000;

/// An item's id finds its record, which has its checksum, its place and its targets. Then come what
/// follows the items, where the functions end and how long the bodies are.
type Parts = (Stored, (SharedBytes, (u32, u32)));

#[derive(Drop)]
pub struct Directory {
    finder: Finder,
    rest: SharedBytes,
    functions_end: u32,
    len: u32,
}

/// An item's bytes, counted from the start of its bodies.
#[derive(Clone, Copy)]
pub struct Piece {
    owner: usize,
    start: u64,
    end: u64,
    checksum: u64,
    is_function: bool,
}

/// Some bodies with only the items that have been read.
#[derive(Drop)]
pub struct Excerpt {
    encoded: Vec<u8>,
    /// How many there are, until that is written.
    declarations: Option<u32>,
}

#[derive(Drop)]
struct Rows {
    records: Writer,
    end: u64,
}

/// The parts of the file. Without `has_directory`, or if it would be too long, the directory is empty.
pub fn to_chunks(bodies: &Bodies, has_directory: bool) -> Vec<Vec<u8>> {
    let (whole, directory, footer) = to_parts(bodies, has_directory);
    vec![whole, directory, footer]
}

/// The same. The first is what [`encoding::to_bytes`] gives.
pub fn to_parts(bodies: &Bodies, has_directory: bool) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let encoded = encoding::to_payload(bodies);
    let (mut directory, mut lengths) = (Vec::new(), (0, 0));
    if has_directory
        && let Some((mut pages, parts)) = parts_of(bodies, &encoded)
        && let found = encoding::to_bytes(&parts)
        && let Ok(len) = u32::try_from(found.len())
        && let Ok(all) = u32::try_from(pages.len().saturating_add(found.len()))
    {
        pages.extend_from_slice(&found);
        (directory, lengths) = (pages, (len, all));
    }
    let mut footer = encoding::to_bytes::<u32>(&lengths.0);
    footer.extend_from_slice(&encoding::to_bytes::<u32>(&lengths.1));
    (encoding::with_checksum(encoded), directory, footer)
}

/// How much of the file is left without the directory, its pages and its lengths.
pub fn without_directory(file: &[u8]) -> Option<usize> {
    let (rest, footer) = file.split_at_checked(file.len().checked_sub(FOOTER_BYTES)?)?;
    rest.len()
        .checked_sub(Directory::lengths_in(footer)?.1 as usize)
}

/// With the pages.
fn parts_of(bodies: &Bodies, encoded: &[u8]) -> Option<(Vec<u8>, Parts)> {
    let functions = u32::try_from(bodies.functions().len()).ok()?;
    let declarations = u32::try_from(bodies.declarations().len()).ok()?;
    let mut rows = Rows {
        records: Writer::new(),
        end: 0,
    };
    rows.skip(count(functions).len());
    'functions: for it in bodies.functions() {
        let mut targets = Vec::new();
        it.add_mentioned(Visible::Generic, &mut targets);
        rows.add(it.id, &encoding::to_payload(it), targets)?;
    }
    let functions_end = u32::try_from(rows.end).ok()?;
    rows.skip(count(declarations).len());
    'declarations: for it in bodies.declarations() {
        let mut targets = Vec::new();
        add_needed(it, &mut targets);
        rows.add(it.id, &encoding::to_payload(it), targets)?;
    }

    let len = u32::try_from(encoded.len()).ok()?;
    let rest = SharedBytes::from_vec(encoded.split_at_checked(rows.end as usize)?.1.to_vec());
    let (pages, finder) = rows.records.finish(false);
    Some((pages, (finder, (rest, (functions_end, len)))))
}

fn count(number: u32) -> Vec<u8> {
    encoding::to_payload(&Compact { number })
}

fn checksum_of(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(encoding::checksum_of(bytes))
}

impl Rows {
    fn add(&mut self, id: ItemId, bytes: &[u8], mut targets: Vec<ItemId>) -> Option<()> {
        targets.sort_unstable();
        targets.dedup();
        let mut record = vec![checksum_of(bytes), place(self.end, bytes.len())];
        for target in targets {
            record.push(target.to_bits());
        }
        let stored = self.records.add(&record)?;
        self.records.name(id.to_bits(), stored, 0, 0);
        self.skip(bytes.len());
        Some(())
    }

    fn skip(&mut self, len: usize) {
        self.end = self.end.saturating_add(len as u64);
    }
}

fn place(start: u64, len: usize) -> u64 {
    start.wrapping_add((len as u64).wrapping_mul(SPLIT))
}

/// Its start and its end.
fn range_of(place: u64) -> (u64, u64) {
    (place % SPLIT, place % SPLIT + place / SPLIT)
}

impl Directory {
    /// It lies just before these last `FOOTER_BYTES` of the file, and its pages before it.
    pub fn lengths_in(footer: &[u8]) -> Option<(u32, u32)> {
        let (own, all) = footer.split_at_checked(LENGTH_BYTES)?;
        Some((
            encoding::from_bytes::<u32>(own).ok()?,
            encoding::from_bytes::<u32>(all).ok()?,
        ))
    }

    pub fn from_vec(bytes: Vec<u8>) -> Option<Self> {
        let parts = encoding::from_shared_bytes::<Parts>(&Arc::new(bytes), 0).ok()?;
        let (finder, (rest, (functions_end, len))) = parts;
        let finder = Finder::new(finder)?;
        Some(Directory {
            finder,
            rest,
            functions_end,
            len,
        })
    }

    /// How far before its pages the bodies start.
    pub fn distance(&self) -> u64 {
        self.len as u64 + CHECKSUM_BYTES
    }

    /// It fails if the place is outside the bodies.
    fn piece(&self, owner: usize, checksum: u64, place: u64) -> Option<Piece> {
        let (start, end) = range_of(place);
        let piece = Piece {
            owner,
            start,
            end,
            checksum,
            is_function: start < self.functions_end as u64,
        };
        (end < self.distance()).then_some(piece)
    }
}

impl Piece {
    /// The position of its directory.
    pub fn owner(&self) -> usize {
        self.owner
    }

    pub fn start(&self) -> u64 {
        self.start
    }

    pub fn end(&self) -> u64 {
        self.end
    }
}

impl Excerpt {
    /// For these pieces of one file, which are then added in order.
    pub fn new(pieces: &[Piece]) -> Option<Self> {
        let functions = pieces.partition_point(|it| it.is_function);
        Some(Excerpt {
            encoded: count(u32::try_from(functions).ok()?),
            declarations: Some(u32::try_from(pieces.len() - functions).ok()?),
        })
    }

    /// `bytes` are those from the offset `from` on. It fails if they lack the item, or if it is damaged.
    pub fn add(&mut self, piece: Piece, bytes: &[u8], from: u64) -> Option<()> {
        let (before, _) = bytes.split_at_checked(piece.end.checked_sub(from)? as usize)?;
        let (_, own) = before.split_at_checked(piece.start.checked_sub(from)? as usize)?;
        if checksum_of(own) != piece.checksum {
            return None;
        }
        if !piece.is_function {
            self.end_functions();
        }
        self.encoded.extend_from_slice(own);
        Some(())
    }

    fn end_functions(&mut self) {
        if let Some(declarations) = self.declarations.take() {
            self.encoded.extend_from_slice(&count(declarations));
        }
    }

    pub fn finish(mut self, directory: &Directory) -> Option<StoredBodies> {
        self.end_functions();
        let Excerpt { mut encoded, .. } = self;
        encoded.extend_from_slice(directory.rest.as_slice());
        encoding::from_shared_payload::<StoredBodies>(&Arc::new(encoded)).ok()
    }
}
