// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An interface's paths, which are looked up where they lie in its file.

ghost { use Rattle.resolve.specs.Paths as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from std.Option use map as option_map };

use super::{id_of, parent_of};
use base::checked::to_u32;
use base::{ItemId, Name, Snapshot};
use encoding::{Keys, Numbers, keys, numbers};
use memo::{Memo, Suits};
use std::sync::Arc;

pub(crate) type Columns = (keys::Columns, (numbers::Columns, Name));

const IDS_IN_A_BUCKET: usize = 2;

const WORDS: u128 = 1 << 64;

/// The crate's name, the listed paths and each that they start with. In a forged file one may be missed.
#[derive(Drop)]
pub(crate) struct StoredPaths {
    ids: Keys,
    /// Twice where each starts, and one more if it isn't listed.
    starts: Numbers,
    text: Name,
    listed: Memo<(Snapshot<Numbers>, Snapshot<Name>), Listed>,
    ghost is_of_text: { (listed.0.value ≡ starts) × (listed.1.value ≡ text) },
}

#[derive(Drop)]
struct Listed {
    paths: Vec<Name>,
}

impl Suits<(Snapshot<Numbers>, Snapshot<Name>)> for Listed {
    ghost suits = { λ it listed. spec.AreInPlace it.0.value it.1.value listed.paths };
}

#[derive(Clone, Copy)]
pub(crate) struct Row<'a> {
    /// Twice the id, and one more if it isn't listed.
    key: u128,
    path: &'a str,
}

impl<'a> Row<'a> {
    fn new(path: &'a str, is_only_above: bool) -> Self
        ensures { spec.IsRowOf result path.now is_only_above }
    {
        let key = id_of(path).to_bits() as u128 * 2 + is_only_above as u128;
        Row { key, path }
    }
}

fn rows_of<'a>(krate: &'a str, listed: &'a [Name]) -> Vec<Row<'a>>
    ensures { spec.AreRowsOf result krate.now listed.now }
{
    let mut rows = vec![Row::new(krate, true)];
    for path in listed {
        rows.push(Row::new(path.as_str(), false));
        add_above(path.as_str(), &mut rows);
    }
    rows
}

fn add_above<'a>(path: &'a str, rows: &mut Vec<Row<'a>>)
    ensures { spec.AddsAbove rows.old rows.new path.now }
{
    let mut next = parent_of(path);
    'parents: for _ in 0..path.len() {
        let Some(parent) = next else {
            break;
        };
        rows.push(Row::new(parent, true));
        next = parent_of(parent);
    }
}

/// The first row of each path stays.
fn lay_out(rows: &[Row<'_>]) -> (Vec<u64>, Vec<u32>, String)
    ensures { spec.AreInOrder rows.now → spec.Lays result.0 result.1 result.2 rows.now }
{
    let (mut ids, mut starts, mut text) = (Vec::new(), Vec::new(), String::new());
    let mut last = None;
    for row in rows {
        if !is_again(last, *row) {
            ids.push((row.key / 2 % WORDS) as u64);
            let twice = text.len().saturating_mul(2);
            starts.push(to_u32(twice.saturating_add((row.key % 2) as usize)));
            text.push_str(row.path);
            last = Some(*row);
        }
    }
    (ids, starts, text)
}

fn is_again(last: Option<Row<'_>>, row: Row<'_>) -> bool
    ensures same { IsTrue result → (it : _) × (last ≡ Some it) × spec.AreAlike it row }
    ensures other { IsFalse result → IfSome last λ it. ¬ spec.AreAlike it row }
{
    match last {
        Some(it) => it.key / 2 == row.key / 2 && it.path == row.path,
        None => false,
    }
}

impl StoredPaths {
    pub(crate) fn columns(krate: &str, listed: &[Name]) -> Columns
        ensures { spec.GivesBack result krate.now listed.now }
    {
        let mut rows = rows_of(krate, listed);
        rows.sort_unstable_by_key(|it| it.key);
        let (ids, starts, text) = lay_out(&rows);
        // The columns count their rows in half a word.
        let _ = to_u32(ids.len());
        (
            Keys::columns(&ids, IDS_IN_A_BUCKET),
            (Numbers::columns(&starts), Name::from_string(text)),
        )
    }

    pub(crate) fn new(columns: Columns) -> Self
        ensures { spec.IsOf result.ids result.starts result.text columns }
    {
        let (ids, (starts, text)) = columns;
        let starts = Numbers::new(starts);
        let listed = Memo::new(&(Snapshot::of(&starts), Snapshot::of(&text)));
        StoredPaths {
            ids: Keys::new(ids),
            starts,
            text,
            listed,
        }
    }

    /// Whether no two overlap in the text.
    pub(crate) fn are_apart(&self) -> bool {
        self.starts.never_fall()
    }

    /// Whether each id has one path, here and in those.
    pub(super) fn agree_with(&self, earlier: &[Arc<StoredPaths>]) -> bool {
        for row in 0..self.ids.len() {
            let (id, own) = (ItemId::from_bits(self.ids.get(row)), self.at(row));
            if earlier
                .iter()
                .any(|it| it.get(id).is_some_and(|known| Some(known) != own))
            {
                return false;
            }
        }
        self.ids.finds_all()
    }

    pub(super) fn len(&self) -> usize {
        self.ids.len()
    }

    pub(super) fn push_ids(&self, out: &mut Vec<ItemId>) {
        for row in 0..self.ids.len() {
            out.push(ItemId::from_bits(self.ids.get(row)));
        }
    }

    #[inline]
    pub(super) fn get(&self, id: ItemId) -> Option<&str>
        ensures {
            (path : _)
            → spec.Gives self.now.ids self.now.starts self.now.text id path
            → option_map (λ it. it.now) result ≡ Some path
        }
    {
        self.at(self.ids.position(id.to_bits())?)
    }

    fn at(&self, row: usize) -> Option<&str>
        ensures finds {
            (path : _)
            → spec.HasPath self.now.starts self.now.text row path
            → option_map (λ it. it.now) result ≡ Some path
        }
        ensures only { IfSome result λ it. spec.HasPath self.now.starts self.now.text row it.now }
    {
        let (text, count) = (self.text.as_str(), self.starts.len());
        if row >= count {
            return None;
        }
        let end = if row + 1 < count {
            self.starts.get(row + 1) / 2
        } else {
            text.len()
        };
        text.get(self.starts.get(row) / 2..end)
    }

    /// They are sorted.
    pub(crate) fn listed(&self) -> &[Name]
        ensures { spec.AreInPlace self.now.starts self.now.text result.now }
    {
        if let Some(listed) = self.listed.get() {
            return &listed.paths;
        }
        let mut paths = Vec::new();
        for row in 0..self.starts.len() {
            if self.starts.get(row) % 2 == 0
                && let Some(path) = self.at(row)
            {
                paths.push(Name::new(path));
            }
        }
        paths.sort_unstable();
        &self.listed.fill(Listed { paths }).paths
    }
}
