// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an answer rests on, and where a body leads.

use crate::data::any_node;
use crate::globals::*;
use crate::hash::{Map, Set};
use crate::limit::{Res, want};
use crate::machine::Machine;
use crate::raw::prefetch;
use crate::term::{Node, Tm};
use std::cell::RefCell;
use std::sync::atomic::Ordering::{Relaxed, Release};

/// The first four have the numbers of the wire.
#[derive(Clone, Copy)]
pub enum Read {
    Interface,
    /// unfolded, or found wanting; of a sealed constant: opened
    Body,
    Native,
    Rank,
    /// a definition's type or a declaration was looked at
    Text,
    /// a symbol was assumed; on the wire, its body was read
    Bound,
    /// a definition was seen to be no seal, which its body's read says too
    Kind,
}

/// On a mention of a data declaration: by a literal, a constructor or an eliminator, whose type has constructors.
pub const LITERAL: u32 = 1 << 31;
/// Beside that, by an eliminator, whose node holds the declaration's counts.
pub const ELIMINATED: u32 = 1 << 30;
pub const MARKS: u32 = LITERAL | ELIMINATED;

const fn bit(kind: Read) -> u32 {
    1 << kind as u32
}

/// With the interface, if it was seen to be no seal and its body was not read.
fn told(read: u32) -> u32 {
    let kind = read & (bit(Read::Kind) | bit(Read::Body)) == bit(Read::Kind);
    read | (u32::from(kind) * bit(Read::Interface))
}

#[derive(Default)]
struct Marks {
    /// an item's id plus one, and what was read of it; a power of two, at most half of them taken
    rows: Vec<[u32; 2]>,
    items: Vec<u32>,
}

/// Items, each above the six bits of what was read of it.
pub type Noted = Box<[u32]>;
const _: () = assert!(MAX_ROWS <= 1 << 26);

/// Whoever looks at an item notes it, also where the machine is only borrowed.
#[derive(Default)]
pub struct Reads(RefCell<Marks>);

impl Marks {
    /// The item's row, or the free row where it belongs.
    #[inline]
    fn row(&self, id: u32) -> usize {
        let last = self.rows.len() - 1;
        let mut at = (id.wrapping_mul(0x9E37_79B9) >> (last as u32).leading_zeros()) as usize;
        while self.rows[at][0] != id + 1 && self.rows[at][0] != 0 {
            at = (at + 1) & last;
        }
        at
    }

    fn read(&self, id: u32) -> u32 {
        self.rows[self.row(id)][1]
    }

    /// Gives the bits that are new.
    #[inline]
    fn mark(&mut self, id: u32, bits: u32) -> u32 {
        let at = self.row(id);
        let [was, read] = self.rows[at];
        if was == 0 {
            self.items.push(id);
        }
        self.rows[at] = [id + 1, read | bits];
        if was == 0 && 2 * self.items.len() > self.rows.len() {
            let wider = vec![[0; 2]; 4 * self.rows.len()];
            for row in std::mem::replace(&mut self.rows, wider)
                .into_iter()
                .filter(|row| row[0] != 0)
            {
                let at = self.row(row[0] - 1);
                self.rows[at] = row;
            }
        }
        bits & !read
    }

    /// The lists of mentions that these new reads of an item bring, each with what it hands on.
    #[inline]
    fn brought<'g>(g: &'g Globals, id: u32, new: u32, to: &mut Vec<(&'g [u32], u32)>) {
        use Read::*;
        let mut bring = |named: &'g [u32], more| {
            if let Some(word) = named.last() {
                prefetch(word);
                to.push((named, more));
            }
        };
        if new & (bit(Text) | bit(Native)) != 0 {
            bring(g.item(id).mentions.own(), new & bit(Native));
        }
        if new & bit(Body) != 0 {
            g.body_mentions(id)
                .into_iter()
                .for_each(|named| bring(named, 0));
        }
    }
}

impl Reads {
    pub fn reset(&mut self) {
        let it = self.0.get_mut();
        if !it.items.is_empty() || it.rows.is_empty() {
            it.items.clear();
            it.items.shrink_to(1 << 12);
            it.rows.clear();
            it.rows.shrink_to(1 << 12);
            it.rows.resize(128, [0; 2]);
        }
    }

    pub fn new() -> Reads {
        let mut it = Reads::default();
        it.reset();
        it
    }

    pub fn add(&self, other: &Reads) {
        let (mut it, other) = (self.0.borrow_mut(), other.0.borrow());
        (other.items.iter()).for_each(|&id| _ = it.mark(id, other.read(id)));
    }

    /// What was noted, to be handed to [`Reads::again`].
    pub fn noted(&self) -> Noted {
        let it = self.0.borrow();
        (it.items.iter().map(|&id| id << 6 | told(it.read(id)) & 63)).collect()
    }

    /// The same, with the interfaces of these.
    pub fn noted_with(&self, named: &[u32]) -> Noted {
        (named.iter())
            .for_each(|&it| _ = self.0.borrow_mut().mark(it & !MARKS, bit(Read::Interface)));
        self.noted()
    }

    /// Adds what [`Reads::noted`] gave, and counts the interfaces of what is noted now in the same way.
    pub fn again(&self, noted: &[u32]) {
        let mut it = self.0.borrow_mut();
        (it.rows.iter_mut()).for_each(|row| row[1] = told(row[1]));
        (noted.iter()).for_each(|&word| _ = it.mark(word >> 6, word & 63));
    }

    #[inline]
    pub fn note(&self, kind: Read, item: u32) {
        self.0.borrow_mut().mark(item, bit(kind));
    }

    pub fn has(&self, kind: Read, item: u32) -> bool {
        self.0.borrow().read(item) & bit(kind) != 0
    }

    /// All on which the answer rests, as on the wire: what was noted, the interface of what the part's terms mention
    /// (`own`), and, in the texts that were read, the sorts of the literals and the declarations that are eliminated.
    pub fn all<'a>(&mut self, g: &'a Globals, own: &'a [u32], mut each: impl FnMut(u8, u32)) {
        use Read::*;
        let it = self.0.get_mut();
        let bound = g.bound.each_ref().map(|d| d.get().map(|d| d.0));
        let mut lists = vec![(own, bit(Interface))];
        for &id in &it.items {
            prefetch(g.item(id));
        }
        for &id in &it.items {
            Marks::brought(g, id, it.read(id), &mut lists);
        }
        let mut next = 0;
        while let Some(&(named, more)) = lists.get(next) {
            // (a list is in order, so that the marked words come last)
            for &word in named.iter().rev() {
                let id = word & !MARKS;
                if word == id && more == 0 {
                    break;
                }
                let met = (word != id || more & bit(Native) != 0) && bound.contains(&Some(id));
                let bits = more & !bit(Native) | (u32::from(met) * bit(Native));
                if bits != 0 || word & ELIMINATED != 0 {
                    let new = it.mark(id, bits | bit(Interface));
                    Marks::brought(g, id, new, &mut lists);
                }
            }
            next += 1;
        }
        for &id in &it.items {
            let (read, (table, outer)) = (it.read(id), g.outer(ItemId(id)));
            // (a built-in definition may not have been named)
            if outer == u32::MAX {
                continue;
            }
            let answered =
                table == 0 && read & bit(Native) != 0 && matches!(g.item(id).decl, Decl::Def(_));
            let looked = read & (bit(Text) | bit(Bound)) != 0;
            let opened = answered || read & bit(Bound) != 0;
            let read =
                told(read) | (u32::from(opened) * bit(Body)) | (u32::from(looked) * bit(Interface));
            (0..4)
                .filter(|k| read >> k & 1 == 1)
                .for_each(|k| each(table << 2 | k, outer));
        }
    }
}

impl<'h> Machine<'h> {
    #[inline]
    pub fn data_decl(&self, d: DataId) -> &'h Data {
        let row = &self.datas[d.0 as usize % self.datas.len()];
        match row.get() {
            Some((at, it)) if at == [d.0, self.epoch] => it,
            _ => {
                self.reads.note(Read::Text, d.0);
                row.set(Some(([d.0, self.epoch], self.g.data(d))));
                self.g.data(d)
            }
        }
    }

    #[inline]
    pub fn record_decl(&self, r: RecId) -> &'h Record {
        let row = &self.records[r.0 as usize % self.records.len()];
        match row.get() {
            Some((at, it)) if at == [r.0, self.epoch] => it,
            _ => {
                self.reads.note(Read::Text, r.0);
                row.set(Some(([r.0, self.epoch], self.g.record(r))));
                self.g.record(r)
            }
        }
    }
}

impl Globals {
    /// It has no body, and gets none.
    pub fn assumed(&self, d: DefId) -> bool {
        match self.def(d).body {
            Body::Late => self.given(d) == Given::Never,
            body => body == Body::Axiom,
        }
    }

    pub fn waits(&self, d: DefId) -> bool {
        self.def(d).body == Body::Late && self.given(d) == Given::Not
    }

    fn body_mentions(&self, id: u32) -> [&[u32]; 2] {
        let item = self.item(id);
        match &item.decl {
            Decl::Def(def) if def.body == Body::Late => [
                item.mentions.own(),
                self.gift(DefId(id))
                    .mentions
                    .get()
                    .map_or(&[], |it| it.own()),
            ],
            Decl::Def(_) => [item.mentions.own(), item.mentions.more()],
            _ => [&[]; 2],
        }
    }

    /// Adds the definitions that these terms name.
    pub fn defs_in(&self, terms: impl IntoIterator<Item = Tm>, all: &mut Vec<u32>) {
        let seen = &mut Default::default();
        for t in terms {
            any_node(&self.terms, t, seen, |node| {
                if let Node::Def(d, _) = node {
                    all.push(d.0);
                }
                false
            });
        }
    }

    fn named_by(&self, id: u32) -> Vec<u32> {
        let item = self.item(id);
        let mut all = [item.mentions.own(), self.body_mentions(id)[1]].concat();
        if let Decl::Def(def) = &item.decl {
            let short = |it: &Mentions, t| (!it.whole()).then_some(t);
            let body = match (def.body, self.given(DefId(id))) {
                (Body::Defined(t), _) => short(&item.mentions, t),
                (_, Given::Body(t)) => {
                    short(self.gift(DefId(id)).mentions.get().expect("given"), t)
                }
                _ => None,
            };
            self.defs_in(
                short(&item.mentions, def.ty).into_iter().chain(body),
                &mut all,
            );
        }
        all
    }

    /// Whether these items lead to `late` through types, bodies and declarations. An item leads to none of a higher level:
    /// its level is its id, or what `lowered` has.
    fn lead_to(&self, late: DefId, named: &[u32], lowered: &mut Map<u32, u32>) -> bool {
        let level = |id: u32| lowered.get(&id).copied().unwrap_or(id);
        let (floor, mut work, mut seen) = (level(late.0), named.to_vec(), Set::default());
        while let Some(word) = work.pop() {
            let id = word & !MARKS;
            if id == late.0 {
                return true;
            }
            if id >= floor && level(id) >= floor && seen.insert(id) {
                work.extend(self.named_by(id));
            }
        }
        lowered.extend(seen.into_iter().map(|id| (id, floor)));
        false
    }

    /// Refuses a body that leads back to the definition.
    pub fn may_give(&self, d: DefId, mentions: &[u32]) -> Res {
        let mut lowered = self.gifts.lock().unwrap_or_else(|e| e.into_inner());
        want(!self.lead_to(d, mentions, &mut lowered), CIRCLE)
    }

    /// A body with its mentions and what is kept of them, or none for ever.
    pub fn give(&self, d: DefId, gift: Option<(Tm, &[u32], Mentions)>) -> Res {
        let mut lowered = self.gifts.lock().unwrap_or_else(|e| e.into_inner());
        want(self.waits(d), "DuplicateDefinition")?;
        let mut body = 1;
        if let Some((t, mentions, kept)) = gift {
            want(!self.lead_to(d, mentions, &mut lowered), CIRCLE)?;
            self.gift(d).mentions.get_or_init(|| kept);
            body = t.0;
        }
        self.gift(d).at.store(self.epoch.load(Relaxed), Relaxed);
        self.gift(d).body.store(body, Release);
        self.epoch.fetch_add(1, Release);
        Ok(())
    }
}

const CIRCLE: &str = "UnknownDefinition";
