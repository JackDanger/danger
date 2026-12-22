// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of items, which all threads share. An item's id here is its place in the table; `outer` is the wire's.
//! What an item is can be seen only here and in the modules below, which load items and hand them out: see [`reads`].

pub mod data;
pub mod held;
pub(crate) mod load;
pub mod need;
pub mod reads;
mod round;
pub mod shape;
pub(crate) mod text;

use crate::hash::Map;
use crate::raw::Apart;
use crate::term::{Builder, Level, Levels, List, Name, Node, SYM, Terms, Tm, ids};
use std::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, AtomicUsize};
use std::sync::{Mutex, OnceLock, RwLock};

ids!(
    ItemId,
    DefId,
    DataId,
    RecId,
    SymId,
    /// Below 2²⁴.
    ConId
);

const MAX_CONS: usize = 1 << 24;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Body {
    Defined(Tm),
    Axiom,
    /// the declared type is to be `Sub A φ u`
    Sealed,
    /// it may come later
    Late,
    /// it is there, and is loaded when it is opened: from the item's part, or else as one that came late
    Withheld(bool),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Given {
    Not,
    /// an axiom from now on
    Never,
    Body(Tm),
}

struct Def {
    levels: u32,
    ty: Tm,
    body: Body,
    /// the higher unfolds first
    rank: u128,
    /// a late body, with the items that it mentions
    gift: AtomicU64,
    /// 0, or one more than the number of the native operation that is bound to it (native.rs)
    native: AtomicU8,
    /// of a sealed constant: the symbols under which it opens
    face: crate::held::Held,
}

impl Def {
    fn given(&self) -> Option<(Tm, List)> {
        let both = self.gift.load(Acquire);
        (both != 0).then_some((Tm((both >> 32) as u32), List(both as u32)))
    }
}

pub type Tele = Box<[Tm]>;

pub struct Record {
    pub levels: u32,
    pub universe: Level,
    pub params: Tele,
    /// of the parameters
    pub names: Box<[Name]>,
    pub labels: crate::term::Labels,
    /// under the parameters and the earlier fields
    pub fields: Tele,
    pub derived: OnceLock<crate::data::RecordInfo>,
}

pub enum Field {
    /// its type, under the parameters and the earlier external fields
    Ext(Tm),
    /// under those, and the earlier domains
    Rec {
        doms: Tele,
        names: Box<[Name]>,
        sort: u32,
        indices: Tele,
    },
}

pub struct Con {
    pub fields: Box<[Field]>,
    pub sort: u32,
    /// under the parameters and the external fields
    pub indices: Tele,
    pub dims: u32,
    /// of the fields, then of the dimensions
    pub names: Box<[Name]>,
    /// [face, term], under the parameters, all fields and the dimensions
    pub boundary: Box<[[Tm; 2]]>,
}

pub struct Sort {
    pub indices: Tele,
    pub names: Box<[Name]>,
}

pub struct Data {
    pub levels: u32,
    pub universe: Level,
    pub params: Tele,
    /// of the parameters
    pub names: Box<[Name]>,
    pub sorts: Box<[Sort]>,
    pub cons: Box<[Con]>,
    /// constructor k is `ConId(first_con.0 + k)`
    pub first_con: ConId,
    pub derived: OnceLock<crate::data::DataInfo>,
}

impl Data {
    pub fn info(&self) -> &crate::data::DataInfo {
        self.derived.get().expect("an installed declaration")
    }
}

enum Decl {
    Def(Def),
    Symbol(Box<held::SymbolInfo>),
    Record(Box<Record>),
    Data(Box<Data>),
}

struct Item {
    /// its id on the wire
    outer: AtomicU32,
    /// the items that its type (of a declaration: any of its terms) and its body mention
    mentions: [List; 2],
    /// of all its terms
    flags: u8,
    decl: Decl,
}

/// What is asked most of an item lies in its row.
#[derive(Clone, Copy)]
struct Brief {
    /// `u32::MAX` of a built-in definition, which is named later
    outer: u32,
    /// its table on the wire, or 3 of a symbol
    kind: u8,
    flags: u8,
    /// it came without a body
    owed: bool,
    mentions: [List; 2],
    /// of a definition: the type of a reference to it
    ty: Tm,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Extension {
    Nat,
    Char,
    String,
}

#[derive(Clone, Copy)]
pub struct ConRef {
    pub data: DataId,
    /// its place in the declaration
    pub at: u32,
    pub fields: u32,
}

/// A table that grows by parts, so that no row moves: of 2¹¹ rows each, in lists of as many.
pub(crate) struct Rows<T> {
    parts: Box<[Part<Part<OnceLock<T>>>]>,
    next: Apart<AtomicU32>,
}

impl<T> Rows<T> {
    pub(crate) fn new() -> Self {
        Rows {
            parts: (0..1 << 9).map(|_| OnceLock::new()).collect(),
            next: Apart::default(),
        }
    }

    /// The first of so many new ids, all below `most`.
    fn ids(&self, count: usize, most: usize) -> u32 {
        let more = |next: u32| (next as usize + count <= most).then(|| next + count as u32);
        self.next
            .0
            .try_update(Relaxed, Relaxed, more)
            .unwrap_or_else(|_| crate::limit::limit(crate::limit::Limit::Ids))
    }

    pub(crate) fn put(&self, id: u32, it: T) {
        // (two threads may load one item: they are alike)
        _ = open(open(&self.parts[(id >> 22) as usize], id >> 11), id).set(it);
    }

    #[inline]
    pub(crate) fn find(&self, id: u32) -> Option<&T> {
        let part = self.parts[(id >> 22) as usize].get()?[(id >> 11) as usize % 2048].get()?;
        part[id as usize % 2048].get()
    }

    #[inline]
    fn get(&self, id: u32) -> &T {
        self.find(id)
            .unwrap_or_else(|| panic!("item {id} has not been loaded"))
    }
}

/// 2¹¹ rows, once one of them is written.
type Part<T> = OnceLock<Box<[T]>>;

fn open<T: Default>(part: &Part<T>, at: u32) -> &T {
    &part.get_or_init(|| (0..2048).map(|_| T::default()).collect())[at as usize % 2048]
}

pub struct Globals {
    pub terms: Terms,
    items: Rows<(Brief, Box<Item>)>,
    cons: Rows<ConRef>,
    /// of a definition that was named before it was loaded: its id on the wire
    named: Rows<u32>,
    /// the operations that are bound, by the id on the wire; how many bindings have been taken in
    natives: Apart<RwLock<Map<u32, u8>>>,
    bindings: Apart<Mutex<usize>>,
    /// how many late bodies have been taken back
    withdrawn: AtomicUsize,
    /// with the number of bindings under which it holds
    lasted: Mutex<(usize, crate::kept::Lasted)>,
    /// the items that stand, each as its id plus one, by table and id on the wire, in a tree of three levels
    standing: Box<[Part<Part<AtomicU32>>]>,
    next_symbol: Apart<AtomicU32>,
    /// the sort of each extension, once it is bound
    bound: [OnceLock<DataId>; 3],
    pub(crate) rules: OnceLock<crate::kan::Rules>,
}

impl Globals {
    /// With room for so many words of terms.
    pub(crate) fn new(words: usize) -> Globals {
        Globals {
            terms: Terms::new(words),
            items: Rows::new(),
            cons: Rows::new(),
            named: Rows::new(),
            natives: Apart::default(),
            bindings: Apart::default(),
            withdrawn: AtomicUsize::new(0),
            lasted: Mutex::new((0, Rows::new().into())),
            standing: (0..3 << 9).map(|_| OnceLock::new()).collect(),
            next_symbol: Apart::default(),
            bound: Default::default(),
            rules: OnceLock::new(),
        }
    }

    fn new_id(&self) -> ItemId {
        ItemId(self.items.ids(1, 1 << 30))
    }

    fn put(&self, id: ItemId, item: Item) {
        let brief = Brief {
            outer: item.outer.load(Relaxed),
            kind: match item.decl {
                Decl::Def(_) => 0,
                Decl::Data(_) => 1,
                Decl::Record(_) => 2,
                Decl::Symbol(_) => 3,
            },
            flags: item.flags,
            owed: matches!(&item.decl, Decl::Def(it) if !matches!(it.body, Body::Defined(_) | Body::Sealed)),
            mentions: item.mentions,
            ty: match &item.decl {
                Decl::Def(it) => it.reference_type(&self.terms),
                _ => Tm(0),
            },
        };
        self.items.put(id.0, (brief, Box::new(item)));
    }

    #[inline]
    fn item(&self, id: u32) -> &Item {
        &self.items.get(id).1
    }

    /// The type of a reference to a definition, if that is loaded.
    #[inline]
    fn type_of_def(&self, d: DefId) -> Option<Tm> {
        self.items.find(d.0).map(|it| it.0.ty)
    }

    /// With the id on the wire.
    #[inline]
    fn brief(&self, id: u32) -> (Brief, u32) {
        match self.items.get(id) {
            (it, item) if it.outer == u32::MAX => (*it, item.outer.load(Relaxed)),
            (it, _) => (*it, it.outer),
        }
    }

    /// None: a definition that has been named and not loaded.
    #[inline]
    fn loaded(&self, id: u32) -> Option<&Item> {
        self.items.find(id).map(|it| &*it.1)
    }

    /// An id that stands for nothing but this one of the wire.
    fn new_named(&self, outer: u32) -> ItemId {
        let id = self.new_id();
        self.named.put(id.0, outer);
        id
    }

    /// The id of a definition, which need not have been loaded.
    fn name_def(&self, outer: u32) -> DefId {
        let new = || {
            self.stand(self.new_named(outer));
            self.standing(0, outer).expect("it stands")
        };
        DefId(self.standing(0, outer).unwrap_or_else(new).0)
    }

    #[inline]
    fn standing(&self, table: u8, outer: u32) -> Option<ItemId> {
        let top = self
            .standing
            .get(usize::from(table) << 9 | (outer >> 22).min(1 << 11) as usize);
        let part = top.filter(|_| outer < 1 << 31)?.get()?[(outer >> 11) as usize % 2048].get()?;
        part[outer as usize % 2048]
            .load(Acquire)
            .checked_sub(1)
            .map(ItemId)
    }

    /// From now on the item stands, unless another has its id on the wire.
    fn stand(&self, id: ItemId) -> bool {
        let (table, outer) = self.outer(id);
        let top = &self.standing[usize::from(table) << 9 | (outer >> 22) as usize];
        let row = open(open(top, outer >> 11), outer);
        row.compare_exchange(0, id.0 + 1, Release, Relaxed).is_ok()
    }

    /// The flag that a value of this item takes.
    #[inline]
    fn sym(&self, id: u32) -> u8 {
        self.items.get(id).0.flags & SYM
    }

    #[inline]
    fn def(&self, d: DefId) -> &Def {
        let Decl::Def(it) = &self.item(d.0).decl else {
            unreachable!()
        };
        it
    }

    #[inline]
    fn symbol(&self, p: SymId) -> &held::SymbolInfo {
        let Decl::Symbol(it) = &self.item(p.0).decl else {
            unreachable!()
        };
        it
    }

    #[inline]
    fn record(&self, r: RecId) -> &Record {
        let Decl::Record(it) = &self.item(r.0).decl else {
            unreachable!()
        };
        it
    }

    #[inline]
    fn data(&self, d: DataId) -> &Data {
        let Decl::Data(it) = &self.item(d.0).decl else {
            unreachable!()
        };
        it
    }

    #[inline]
    fn con(&self, c: ConId) -> ConRef {
        *self.cons.get(c.0)
    }

    /// Ids for the constructors of `data`, which have these numbers of fields; the first is returned.
    fn new_cons(&self, data: DataId, fields: impl ExactSizeIterator<Item = u32>) -> ConId {
        let first = self.cons.ids(fields.len(), MAX_CONS);
        for (at, fields) in (0..).zip(fields) {
            self.cons.put(first + at, ConRef { data, at, fields });
        }
        ConId(first)
    }

    /// The node of a `Def`, `Data`, `Elim`, `Record` or `PathCon`. (That of a definition may be made before it is loaded.)
    fn reference(&self, b: &mut Builder, node: Node) -> Tm {
        let sym = match node {
            Node::Def(d, _) if (d.0 as usize) < crate::text::BUILT_IN.len() => 0,
            _ => SYM,
        };
        b.mk_flagged(node, sym)
    }

    fn elim_node(&self, b: &mut Builder, d: DataId, sort: u32, ls: Levels) -> Tm {
        let data = self.data(d);
        let shared = data.params.len() + data.sorts.len() + data.cons.len();
        let indices = data.sorts[sort as usize].indices.len();
        self.reference(b, Node::Elim(d, sort, ls, shared as u32, indices as u32))
    }

    /// A late body; another thread may have given it.
    fn give(&self, d: DefId, body: Tm, mentions: List) {
        let both = u64::from(body.0) << 32 | u64::from(mentions.0);
        _ = (self.def(d).gift).compare_exchange(0, both, Release, Relaxed);
    }

    /// The table and the id that the item has on the wire.
    fn outer(&self, id: ItemId) -> (u8, u32) {
        match self.items.find(id.0) {
            None => (0, *self.named.get(id.0)),
            Some((it, item)) if it.outer == u32::MAX => (0, item.outer.load(Relaxed)),
            Some((it, _)) => (it.kind % 3, it.outer),
        }
    }

    fn sort_of(&self, x: Extension) -> Option<DataId> {
        self.bound[x as usize].get().copied()
    }
}
