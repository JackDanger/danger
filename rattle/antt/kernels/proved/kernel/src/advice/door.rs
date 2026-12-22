// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an answer rests on, and the ranks of definitions.
use super::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};

pub const INTERFACE: u8 = 0;
pub const BODY: u8 = 1;
pub const NATIVE: u8 = 2;
pub const RANK: u8 = 3;

/// A table by the wire's ids, which have gaps.
pub struct ById<X>(Vec<Vec<X>>);

impl<X> Default for ById<X> {
    fn default() -> Self {
        ById(Vec::new())
    }
}

impl<X: Default> ById<X> {
    #[inline(always)]
    pub fn get(&self, id: u64) -> Option<&X> {
        self.0.get(id as usize >> 12)?.get(id as usize & 4095)
    }

    #[inline(always)]
    pub fn at(&mut self, id: u64) -> &mut X {
        if self.get(id).is_none() {
            self.grow(id as usize >> 12, id as usize & 4095);
        }
        &mut self.0[id as usize >> 12][id as usize & 4095]
    }

    #[cold]
    fn grow(&mut self, page: usize, at: usize) {
        self.0.resize_with(self.0.len().max(page + 1), Vec::new);
        self.0[page].resize_with((at | 63) + 1, X::default);
    }
}

/// The same for ids below 2³¹, of which all hands share one. It takes no lock.
pub struct Board<X>(Box<[Page<Page<X, 512>, 2048>; 2048]>);
type Page<X, const N: usize> = OnceLock<Box<[X; N]>>;

fn page<X: Default, const N: usize>() -> Box<[X; N]> {
    Vec::from_iter((0..N).map(|_| X::default()))
        .try_into()
        .ok()
        .expect("a page")
}

impl<X> Default for Board<X> {
    fn default() -> Self {
        Board(page())
    }
}

impl<X: Default> Board<X> {
    #[inline(always)]
    pub fn get(&self, id: u64) -> Option<&X> {
        Some(
            &self.0.get(id as usize >> 20)?.get()?[id as usize >> 9 & 2047].get()?
                [id as usize & 511],
        )
    }

    pub fn at(&self, id: u64) -> &X {
        &self.0[id as usize >> 20].get_or_init(page)[id as usize >> 9 & 2047].get_or_init(page)
            [id as usize & 511]
    }
}

#[derive(Default)]
pub struct State {
    /// under `4 * id + table`, a bit for each kind of read in this frame; and where there are any
    pub seen: ById<u8>,
    pub reads: Vec<u64>,
    /// the high half first
    pub ranks: Arc<Board<[AtomicU64; 2]>>,
    /// the definitions that a judgment asks to have unfolded first, in order
    pub first: Vec<u64>,
    /// the declarations to which nat, char and string are bound
    pub sorts: [Option<u64>; 3],
    /// the definition on the shelf at which the task stopped
    pub wanted: Option<u64>,
    /// the machine only loads, so its reads are not noted
    pub loads: bool,
}

impl State {
    pub fn begin_task(&mut self) {}

    #[inline(always)]
    pub fn note(&mut self, table: u64, id: u64, kind: u8) {
        let seen = self.seen.at(id << 2 | table);
        if *seen == 0 {
            self.reads.push(id << 2 | table);
        }
        *seen |= 1 << kind;
    }
}

#[inline(always)]
pub fn read(a: &mut Advice, kind: u8, id: u64) {
    match kind {
        _ if a.door.loads => {}
        DEF => a.door.note(0, id, INTERFACE),
        DATA => a.door.note(1, id, INTERFACE),
        RECORD => a.door.note(2, id, INTERFACE),
        APP => [BODY, NATIVE]
            .into_iter()
            .for_each(|kind| a.door.note(0, id, kind)),
        NAT => a.door.sorts[id as usize]
            .into_iter()
            .for_each(|d| a.door.note(1, d, NATIVE)),
        _ => {}
    }
}

/// Of the definition of this id: the greater unfolds first.
pub fn rank(a: &mut Advice, id: u64) -> (bool, u128, u64) {
    a.door.note(0, id, RANK);
    let rank = a.door.ranks.get(id).map_or(0, |it| {
        it.iter()
            .fold(0, |n, half| n << 64 | u128::from(half.load(Relaxed)))
    });
    (a.door.first.binary_search(&id).is_ok(), rank, id)
}

/// The entry of a definition whose body is still to come has STAR for its seal.
#[inline(always)]
pub fn is_late(entry: T) -> bool {
    tag(kid(entry, 2)) == STAR
}

/// Of a stub, the place of the entry on the shelf.
#[inline(always)]
pub fn shelf_place(row: T) -> Option<usize> {
    (tag(row) == LIST && is_late(row)).then(|| (aux(kid(row, 2)) as usize).checked_sub(1))?
}

/// The entry has a seal that does not hold.
#[inline(always)]
pub fn is_shut(a: &mut Advice, cx: T, entry: T) -> bool {
    !is_none(kid(entry, 2)) && !is_late(entry) && !super::cof::opens(a, cx, kid(entry, 2))
}

/// Whether `globals::body_text` may give a body, with no read of it: false of a shut seal, and of an axiom once it was found one.
#[inline(always)]
pub fn may_unfold(a: &mut Advice, g: &G, cx: T, c: T) -> bool {
    let entry = crate::globals::find(g, DEF, aux(c));
    a.door.note(0, aux(c), INTERFACE);
    let wanting =
        is_none(kid(entry, 1)) && !is_late(entry) && *a.door.seen.at(aux(c) << 2) >> BODY & 1 == 1;
    !wanting && !is_shut(a, cx, entry)
}

#[inline(always)]
pub fn opens(a: &mut Advice, cx: T, c: T, entry: T) -> bool {
    if is_shut(a, cx, entry) {
        return false;
    }
    if shelf_place(entry).is_some() {
        a.door.wanted = Some(aux(c));
        stop(Stop::Limit(4))
    }
    if is_late(entry) && a.code.bets > 0 {
        a.until = 0;
        return false;
    }
    a.door.note(0, aux(c), BODY);
    if is_late(entry) {
        stop(Stop::Limit(4))
    }
    true
}

/// The names that a session has met. A name keeps its number, so the two functions below are functions of their arguments.
#[derive(Default)]
pub struct Names(std::sync::RwLock<Numbered>);

type Numbered = (HashMap<Vec<u8>, u64>, Vec<Vec<u8>>);

pub fn number(names: &Names, name: &[u8]) -> u64 {
    let known = names.0.read().expect("names").0.get(name).copied();
    known.unwrap_or_else(|| {
        let (numbers, all) = &mut *names.0.write().expect("names");
        *numbers
            .entry(name.to_vec())
            .or_insert_with(|| (all.len() as u64, all.push(name.to_vec())).0)
    })
}

pub fn spelling(names: &Names, number: u64) -> Vec<u8> {
    names.0.read().expect("names").1[number as usize].clone()
}
