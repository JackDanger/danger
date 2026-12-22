// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same lists, in the forms that no longer change.

ghost { from Rattle.encoding.specs.Keys use NeverFall, position_of };
ghost { use Rattle.types.specs.Internal.Listed as spec };
ghost { from Rattle.types.specs.Internal.Layered use filed, found_in, pairs_in };
ghost { from Rattle.types.specs.Internal.Relisted use GivesBack, lists_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_or };

mod layers;
mod writing;

use super::IdLists;
use base::{ItemId, Snapshot};
use base::checked::to_u32;
use encoding::{Keys, Numbers, Words, keys, numbers};
use layers::Layers;
use memo::{Memo, Suits};
use parallel::Shards;
use std::sync::Arc;

/// A key, and an id in its list.
type Pair = (ItemId, ItemId);

/// The keys, where each list starts, the lists, and the ids that aren't known otherwise.
pub type Stored = ((keys::Columns, numbers::Columns), (numbers::Columns, Words));

const LISTS_IN_A_CHUNK: usize = 16;

/// A library's lists.
#[derive(Drop)]
pub struct Listings {
    form: Form,
}

#[derive(Drop)]
enum Form {
    /// In order, without repeats.
    Pairs(Vec<Pair>),
    File(Arc<Table>),
}

/// They are looked up where they lie in the file.
#[derive(Drop)]
struct Table {
    keys: Keys,
    lists: Lists,
    chunks: Vec<Memo<Place, Box<Chunk>>>,
    ghost has_chunks: { (length keys.keys / 16 < length chunks) × spec.ArePlaces lists chunks },
}

#[derive(Drop)]
struct Lists {
    starts: Numbers,
    /// Positions in `known` and then `others`.
    listed: Numbers,
    known: Words,
    others: Words,
}

/// Which chunk of which lists. It has no bytes.
#[derive(Drop)]
struct Place {
    lists: Snapshot<Lists>,
    number: Snapshot<usize>,
}

/// The ids of some lists in turn, which are read on first use.
#[derive(Drop)]
struct Chunk {
    ids: Vec<ItemId>,
    /// Where each list starts in them, and where the last ends.
    starts: [u32; LISTS_IN_A_CHUNK + 1],
}

impl Suits<Place> for Box<Chunk> {
    ghost suits = {
        λ place chunk. spec.HasFirst place.lists.value place.number.value chunk.ids chunk.starts 16
    };
}

/// Those of several libraries together, for many [`IdLists`] to start from.
#[derive(Clone, Drop)]
pub struct SharedLists {
    layers: Arc<Layers>,
}

impl Listings {
    pub fn new(mut pairs: Vec<Pair>) -> Self {
        pairs.sort_unstable();
        pairs.dedup();
        Listings {
            form: Form::Pairs(pairs),
        }
    }

    /// A reader has the `known` ids, which rise.
    pub fn stored(pairs: Vec<Pair>, known: &[ItemId]) -> Stored
        ensures {
            NeverFall known.now → length pairs < 2 ^ 32 → GivesBack result known.now pairs
        }
    {
        writing::stored(&pairs, known)
    }

    /// It is `None` if lists overlap. In a forged file a list may be missed, or lack ids.
    pub fn from_stored(stored: Stored, known: Words) -> Option<Self> {
        let table = Table::new(stored, known);
        table.lists.starts.never_fall().then(|| Listings {
            form: Form::File(Arc::new(table)),
        })
    }

    /// How many ids they have in all.
    pub fn len(&self) -> usize {
        match &self.form {
            Form::Pairs(pairs) => pairs.len(),
            Form::File(table) => table.lists.listed.len(),
        }
    }

    pub fn push_list(&self, key: ItemId, out: &mut Vec<ItemId>) {
        match &self.form {
            Form::Pairs(pairs) => {
                let (_, later) = pairs.split_at(pairs.partition_point(|it| it.0 < key));
                out.extend(later.iter().take_while(|it| it.0 == key).map(|it| it.1));
            }
            Form::File(table) => {
                if let Some(position) = table.find(key) {
                    table.lists.push_list(position, out);
                }
            }
        }
    }

    fn push_pairs(&self, out: &mut Vec<Pair>)
        ensures { out.new ≡ out.old ++ pairs_in self.now }
    {
        match &self.form {
            Form::Pairs(pairs) => out.extend_from_copies(pairs),
            Form::File(table) => table.push_pairs(out),
        }
    }

    pub fn add_to(&self, shards: &mut Shards<IdLists>) {
        match &self.form {
            Form::Pairs(pairs) => add_pairs(pairs, shards),
            Form::File(table) => {
                let mut pairs = Vec::with_capacity(table.lists.listed.len());
                table.push_pairs(&mut pairs);
                add_pairs(&pairs, shards);
            }
        }
    }

    /// How many ids it has in a file.
    fn stored_len(&self) -> usize {
        match &self.form {
            Form::Pairs(_) => 0,
            Form::File(table) => table.lists.listed.len(),
        }
    }
}

fn add_pairs(pairs: &[Pair], shards: &mut Shards<IdLists>) {
    for &(key, id) in pairs {
        shards.of_mut(key).insert(key, id);
    }
}

fn cells(lists: &Lists, count: usize) -> Vec<Memo<Place, Box<Chunk>>>
    ensures { (length result ≡ count) × spec.ArePlaces lists.now result }
{
    let mut cells = Vec::with_capacity(count);
    for number in 0..count {
        cells.push(Memo::new(&Place {
            lists: Snapshot::of(lists),
            number: Snapshot::of(&number),
        }));
    }
    cells
}

impl Lists {
    /// After the last list, it is where that ends.
    #[inline(always)]
    fn start(&self, position: usize) -> usize
        ensures value { result ≡ spec.start_of self.now position }
        ensures inside { result ≤ self.now.listed.count }
    {
        if position < self.starts.len() {
            self.starts.get(position).min(self.listed.len())
        } else {
            self.listed.len()
        }
    }

    #[inline]
    fn id(&self, index: usize) -> Option<ItemId>
        requires { index < self.now.listed.count }
        ensures { result ≡ spec.id_at self.now index }
    {
        let (position, known) = (self.listed.get(index), self.known.len());
        if position < known {
            Some(ItemId::from_bits(self.known.get(position)))
        } else if position - known < self.others.len() {
            Some(ItemId::from_bits(self.others.get(position - known)))
        } else {
            None
        }
    }

    fn push_list(&self, position: usize, out: &mut Vec<ItemId>)
        requires { position < 2 ^ 63 }
        ensures { out.new ≡ out.old ++ spec.list_at self.now position }
    {
        let (start, end) = (self.start(position), self.start(position + 1));
        out.reserve(end.saturating_sub(start));
        for index in start..end {
            if let Some(id) = self.id(index) {
                out.push(id);
            }
        }
    }

    fn chunk(&self, number: usize) -> Chunk
        requires { number < 2 ^ 58 }
        ensures { spec.HasFirst self.now number result.ids result.starts 16 }
    {
        let (first, mut ids) = (number * LISTS_IN_A_CHUNK, Vec::new());
        let end = self.start(first + LISTS_IN_A_CHUNK);
        ids.reserve(end.saturating_sub(self.start(first)));
        let mut starts = [0u32; LISTS_IN_A_CHUNK + 1];
        for list in 0..LISTS_IN_A_CHUNK {
            self.push_list(first + list, &mut ids);
            starts[list + 1] = to_u32(ids.len());
        }
        Chunk { ids, starts }
    }
}

impl Table {
    fn new(stored: Stored, known: Words) -> Self
        ensures keys { (result.keys.keys ≡ stored.0.0.0) × (result.keys.starts ≡ stored.0.0.1) }
        ensures lists { result.lists ≡ lists_of stored known }
    {
        let ((keys, starts), (listed, others)) = stored;
        let keys = Keys::new(keys);
        let lists = Lists {
            starts: Numbers::new(starts),
            listed: Numbers::new(listed),
            known,
            others,
        };
        let chunks = cells(&lists, keys.len() / LISTS_IN_A_CHUNK + 1);
        Table {
            keys,
            lists,
            chunks,
        }
    }

    #[inline(always)]
    fn find(&self, key: ItemId) -> Option<usize>
        ensures value { result ≡ position_of self.now.keys.keys self.now.keys.starts key }
        ensures inside { IfSome result λ it. (it < length self.now.keys.keys) × (it < 2 ^ 61) }
    {
        self.keys.position(key.to_bits())
    }

    #[inline(always)]
    fn get(&self, key: ItemId) -> Option<&[ItemId]>
        ensures { found_in result ≡ filed self.now key }
    {
        let position = self.find(key)?;
        let chunk = self.chunk(position / LISTS_IN_A_CHUNK);
        let list = position % LISTS_IN_A_CHUNK;
        let (start, end) = (chunk.starts[list], chunk.starts[list + 1]);
        Some(&chunk.ids[start as usize..end as usize])
    }

    #[inline(always)]
    fn chunk(&self, number: usize) -> &Chunk
        requires { (number ≤ length self.now.keys.keys / 16) × (number < 2 ^ 58) }
        ensures { spec.HasFirst self.now.lists number result.now.ids result.now.starts 16 }
    {
        match self.chunks[number].get() {
            Some(chunk) => chunk,
            None => self.read_chunk(number),
        }
    }

    #[inline(never)]
    fn read_chunk(&self, number: usize) -> &Chunk
        requires { (number ≤ length self.now.keys.keys / 16) × (number < 2 ^ 58) }
        ensures { spec.HasFirst self.now.lists number result.now.ids result.now.starts 16 }
    {
        self.chunks[number].fill(Box::new(self.lists.chunk(number)))
    }

    fn push_pairs_at(&self, position: usize, out: &mut Vec<Pair>)
        requires { position < length self.now.keys.keys × position < 2 ^ 61 }
        ensures {
            let key = get_or self.now.keys.keys position 0 in
            out.new ≡ out.old ++ spec.with_key key (spec.list_at self.now.lists position)
        }
    {
        let key = ItemId::from_bits(self.keys.get(position));
        for index in self.lists.start(position)..self.lists.start(position + 1) {
            if let Some(id) = self.lists.id(index) {
                out.push((key, id));
            }
        }
    }

    fn push_pairs(&self, out: &mut Vec<Pair>)
        ensures {
            let keys = self.now.keys.keys in
            out.new ≡ out.old ++ spec.first_pairs keys self.now.lists (length keys)
        }
    {
        for position in 0..self.keys.len() {
            self.push_pairs_at(position, out);
        }
    }
}

impl SharedLists {
    pub fn of(all: &[&Listings]) -> Self {
        let mut all = all.to_vec();
        all.sort_unstable_by_key(|it| it.stored_len());
        let (longest, second) = (take_table(&mut all), take_table(&mut all));
        SharedLists {
            layers: Arc::new(Layers::of(longest, second, &all)),
        }
    }

    /// Shards that start with these lists.
    pub fn shards(&self, count: usize) -> Shards<IdLists> {
        let mut others = Vec::new();
        for _ in 1..count {
            others.push(IdLists::above(self));
        }
        Shards::of_parts(IdLists::above(self), others)
    }

    #[inline(always)]
    pub(super) fn get(&self, key: ItemId) -> Option<&[ItemId]> {
        self.layers.get(key)
    }
}

/// The last one's, or else an empty one.
fn take_table(all: &mut Vec<&Listings>) -> Arc<Table> {
    if let Some(last) = all.last()
        && let Form::File(table) = &last.form
    {
        let table = table.clone();
        all.pop();
        return table;
    }
    Arc::new(Table::new(Listings::stored(Vec::new(), &[]), Words::of(&[])))
}
