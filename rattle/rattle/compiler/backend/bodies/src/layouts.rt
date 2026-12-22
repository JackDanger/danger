// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Codegen interfaces. A crate uses few of a library's items, so one from a file decodes them on first use.

ghost { from Rattle.encoding.specs.File use read_file };
ghost { from Rattle.mir_library.specs.Layouts use format as format_of_File };
ghost { from RattleLemmas.Options use IfSome };

mod shelf;
mod writing;

use base::ItemId;
use codegen::{Named, Unit};
use encoding::{Encode, SharedBytes};
use mir::{PackedDeclaration, PackedFunction};
use shelf::Directory;
pub use shelf::{Found, Label, Load, Shelf, Shelved};
use std::marker::Model;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering::Relaxed;
pub use writing::to_bytes;

/// The functions, the declarations, and the bytes of both.
type File = (Directory, (Directory, SharedBytes));

/// Both lists are sorted by id.
#[derive(Clone, Drop)]
pub enum Layouts {
    Made(Arc<Unit>),
    Stored(Arc<StoredUnit>),
}

/// A [`Unit`] in its file.
#[derive(Drop)]
pub struct StoredUnit {
    functions: Shelf<Found<PackedFunction>>,
    declarations: Shelf<Found<PackedDeclaration>>,
    is_damaged: AtomicBool,
    checksum: u64,
    /// That of the interface's file that was made with it.
    partner: Option<u64>,
    /// Those of the files that were read to make it, sorted.
    inputs: Vec<u64>,
}

impl Model for StoredUnit {
    ghost Value = { List ℕ × List ℕ };

    ghost StoredUnit = {
        λ functions declarations is_damaged checksum partner inputs. (functions, declarations)
    };
}

impl Layouts {
    pub fn is_shared_with(&self, other: &Self) -> bool {
        match (self, other) {
            (Layouts::Made(a), Layouts::Made(b)) => Arc::ptr_eq(a, b),
            (Layouts::Stored(a), Layouts::Stored(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }

    /// That of the file that it was read from.
    pub fn checksum(&self) -> Option<u64> {
        match self {
            Layouts::Made(_) => None,
            Layouts::Stored(it) => Some(it.checksum),
        }
    }

    /// Whether an item that was asked for isn't MIR. It was then taken to be missing.
    pub fn is_damaged(&self) -> bool {
        matches!(self, Layouts::Stored(it) if it.is_damaged.load(Relaxed))
    }

    pub fn declaration(&self, id: ItemId) -> Option<&Named<PackedDeclaration>> {
        match self {
            Layouts::Made(it) => search(it.declarations(), id),
            Layouts::Stored(it) => it.load(it.declarations().search(id)?),
        }
    }

    pub fn function(&self, id: ItemId) -> Option<&Named<PackedFunction>> {
        match self {
            Layouts::Made(it) => search(it.functions(), id),
            Layouts::Stored(it) => it.load(it.functions().search(id)?),
        }
    }

    pub fn has(&self, id: ItemId) -> bool {
        match self {
            Layouts::Made(it) => search(it.declarations(), id).is_some()
                || search(it.functions(), id).is_some(),
            Layouts::Stored(it) => it.declarations().search(id).is_some()
                || it.functions().search(id).is_some(),
        }
    }

    /// Those of a declaration and of a function.
    pub fn names_of(&self, id: ItemId) -> [Option<Label<'_>>; 2] {
        match self {
            Layouts::Made(it) => [
                search(it.declarations(), id).map(label_of),
                search(it.functions(), id).map(label_of),
            ],
            Layouts::Stored(it) => [
                it.declarations().search(id).map(|it| it.label()),
                it.functions().search(id).map(|it| it.label()),
            ],
        }
    }

    /// The declarations' come first.
    pub fn add_ids(&self, out: &mut Vec<ItemId>) {
        match self {
            Layouts::Made(it) => {
                add_ids(it.declarations(), out);
                add_ids(it.functions(), out);
            }
            Layouts::Stored(it) => {
                it.declarations().add_ids(out);
                it.functions().add_ids(out);
            }
        }
    }

    /// Adds the ids that only one has, or that have other items. It is `None` if either is a file's.
    pub fn add_differences(&self, other: &Self, out: &mut Vec<ItemId>) -> Option<()> {
        let (Layouts::Made(a), Layouts::Made(b)) = (self, other) else {
            return None;
        };
        add_different(a.declarations(), b.declarations(), out);
        add_different(a.functions(), b.functions(), out);
        Some(())
    }

    /// With all of its items decoded.
    pub fn to_unit(&self) -> Arc<Unit> {
        match self {
            Layouts::Made(it) => it.clone(),
            Layouts::Stored(it) => Arc::new(Unit::new(
                it.load_all(it.functions()),
                it.load_all(it.declarations()),
            )),
        }
    }
}

impl StoredUnit {
    /// The file has the unit from `start` on. This tests its checksum.
    /// It takes its partner's checksum, and then its inputs'.
    pub fn from_vec(file: Vec<u8>, start: usize, checksums: &[u64]) -> Option<Self>
        ensures {
            IfSome result λ it.
              IfSome (read_file format_of_File (drop start file)) λ read. it ≡ (read.0.0.0, read.1.0.0.0)
        }
    {
        if start > file.len() {
            return None;
        }
        let file = Arc::new(file);
        let read = encoding::from_shared_bytes::<File>(&file, start).ok()?;
        let (functions, (declarations, bytes)) = read;
        let functions = Shelf::new(functions, bytes.clone())?;
        let declarations = Shelf::new(declarations, bytes)?;
        let mut inputs: Vec<u64> = match checksums.split_first() {
            Some((_, rest)) => rest.to_vec(),
            None => Vec::new(),
        };
        inputs.sort_unstable();
        Some(StoredUnit {
            functions,
            declarations,
            is_damaged: AtomicBool::new(false),
            checksum: encoding::stored_checksum(&file),
            partner: checksums.first().copied(),
            inputs,
        })
    }

    pub fn is_partner_of(&self, checksum: Option<u64>) -> bool {
        checksum.is_some() && self.partner == checksum
    }

    /// Whether it was made from this file, and from the interface that was made with it.
    pub fn was_made_from(&self, other: &StoredUnit) -> bool {
        matches!(other.partner, Some(it) if self.inputs.binary_search(&it).is_ok())
            && self.inputs.binary_search(&other.checksum).is_ok()
    }

    #[total]
    pub fn functions(&self) -> &Shelf<Found<PackedFunction>>
        ensures { result.now ≡ self.now.0 }
    {
        &self.functions
    }

    #[total]
    pub fn declarations(&self) -> &Shelf<Found<PackedDeclaration>>
        ensures { result.now ≡ self.now.1 }
    {
        &self.declarations
    }

    /// It takes one of its own items.
    #[inline]
    pub fn load<'a, T>(&self, item: Shelved<'a, Found<T>>) -> Option<&'a Named<T>>
    where
        T: Encode + Drop + Send + Sync,
    {
        let found = item.get().as_ref();
        if found.is_none() {
            self.is_damaged.store(true, Relaxed);
        }
        found
    }

    fn load_all<T>(&self, shelf: &Shelf<Found<T>>) -> Vec<Named<T>>
    where
        T: Clone + Encode + Drop + Send + Sync,
    {
        let mut all = Vec::with_capacity(shelf.len());
        for index in 0..shelf.len() {
            all.extend(self.load(shelf.at(index)).cloned());
        }
        all
    }
}

fn label_of<T>(item: &Named<T>) -> Label<'_> {
    Label::InFile(item.name().as_str().as_bytes())
}

fn search<T>(sorted: &[Named<T>], id: ItemId) -> Option<&Named<T>> {
    sorted.get(sorted.binary_search_by_key(&id, |it| it.id()).ok()?)
}

trait Packed {
    fn is_like(&self, other: &Self) -> bool;
}

impl Packed for PackedDeclaration {
    #[total]
    fn is_like(&self, other: &Self) -> bool {
        self.is_same(other)
    }
}

impl Packed for PackedFunction {
    #[total]
    fn is_like(&self, other: &Self) -> bool {
        self.is_same(other)
    }
}

/// Both lists are sorted by id.
fn add_different<T: Packed>(old: &[Named<T>], new: &[Named<T>], out: &mut Vec<ItemId>) {
    // TODO(assigned-slices): take these as `mut` parameters, once the proof that is generated for a loop that assigns them checks.
    let (mut old, mut new) = (old, new);
    while let (Some(a), Some(b)) = (old.first(), new.first()) {
        let (left, right) = (a.id(), b.id());
        if left != right || a.name() != b.name() || !a.item().is_like(b.item()) {
            out.push(left.min(right));
        }
        old = &old[(left <= right) as usize..];
        new = &new[(right <= left) as usize..];
    }
    add_ids(old, out);
    add_ids(new, out);
}

fn add_ids<T>(items: &[Named<T>], out: &mut Vec<ItemId>) {
    for item in items {
        out.push(item.id());
    }
}
