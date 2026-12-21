// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which bodies go on the shelf, how they are packed, and when they come back. `admit::packs` tests the packing.
//! Like advice, this file is trusted only to keep no tree between calls.
//!
//! Most of a library is proofs behind seals that nothing opens. So a large body stays packed until a part other than its seal
//! names it or the seal's symbol, or a task asks for it.
use crate::*;
use kernel::advice::door::{Board, is_late, shelf_place};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use store::{Heap, T, aux, kid, len, tag, word};

type Map<X> = HashMap<u64, X, std::hash::BuildHasherDefault<advice::cof::Mix>>;

/// By symbol: 1 + the id that its seal holds, or 0.
pub type Held = Board<AtomicU32>;

/// The fewest nodes that are worth packing: of a definition, which is unpacked once it is named, and of a late body.
const LARGE: [usize; 2] = if cfg!(miri) { [16, 1] } else { [8192, 32] };
/// A task that has stopped for so many bodies gets all on which it rests.
const TRIES: usize = 8;

/// The part is loaded in the draft heap.
pub fn is_drafted(p: &Part) -> bool {
    match p.body {
        Body::Def(_, 0, ..) => !p.trusted && p.nodes.len() >= LARGE[0],
        // (antt-core sends a body late only if nothing opens it)
        Body::Gift(_) => !p.trusted && p.nodes.len() >= LARGE[1],
        Body::Judge(..) => true,
        _ => false,
    }
}

fn place(g: &G, id: u64) -> Option<usize> {
    shelf_place(stored(&g.pages, key(DEF, id)))
}

/// The definitions to take from the shelf before the part is tried.
pub fn due(held: &Held, g: &G, p: &Part) -> Vec<u64> {
    let absent = |row| tag(row) == LIST && is_late(row);
    let named = |tag| {
        p.nodes
            .iter()
            .filter(move |n| n.tag == tag && n.a < 1 << 31)
            .map(|n| n.a)
    };
    let def = |n: u32| u64::from(n).checked_sub(1);
    let mut ids = Vec::from_iter(named(1).filter(|&id| absent(stored(&g.pages, key(DEF, id)))));
    if let (Body::Def(_, 2, ..), &[id]) = (&p.body, &ids[..]) {
        // (a seal's own symbol is as a rule its newest)
        ids = Vec::from_iter(named(49).max().map_or(Some(id), |symbol| {
            def(held.at(symbol).swap(id as u32 + 1, Relaxed))
        }));
    } else {
        ids.extend(named(49).filter_map(|symbol| def(held.get(symbol)?.load(Relaxed))));
    }
    ids.extend(
        matches!(p.body, Body::BindOp(..))
            .then_some(p.id)
            .filter(|&id| id < 1 << 31),
    );
    ids.retain(|&id| place(g, id).is_some());
    ids
}

/// The places of those that are still there, for a task that has stopped so many times.
pub fn places(s: &admit::Session, p: &Part, ids: &[u64], stops: usize) -> Vec<usize> {
    let mut all = Vec::from_iter(ids.iter().filter_map(|&id| place(&s.g, id)));
    if stops >= TRIES {
        let mut work = Vec::from_iter(
            books::named(p)
                .map(|(table, id)| id * 6 + table)
                .chain(ids.iter().map(|&id| key(DEF, id))),
        );
        let mut seen = HashSet::new();
        while let Some(k) = work.pop() {
            if seen.insert(k) {
                let names = stored(&s.order, k);
                work.extend((0..len(names)).map(|i| aux(kid(names, i))));
                all.extend((k % 6 == 0).then(|| place(&s.g, k / 6)).flatten());
            }
        }
    }
    all.sort_unstable();
    all.dedup();
    all
}

/// Spells out the nodes that lie in the draft heap; all others are given.
pub fn pack(draft: &Heap, root: T) -> Packed {
    let (mut given, mut code, mut made) = (Vec::new(), Vec::with_capacity(1024), 0);
    let mut places = Map::with_capacity_and_hasher(256, Default::default());
    // the nodes that are begun, each with how many of its kids are; and the numbers of those kids, a made one's by its count
    let (mut begun, mut kids, mut next) = (
        Vec::<(T, usize)>::with_capacity(64),
        Vec::<u64>::with_capacity(128),
        root,
    );
    let number = |made: u64, n: u64| if n.is_multiple_of(4) { 4 * made - n } else { n };
    loop {
        if tag(next) == BVAR {
            kids.push(4 * aux(next) + 2);
        } else if !store::owns(draft, next) {
            kids.push(
                *places
                    .entry(word(next))
                    .or_insert_with(|| (4 * given.len() as u64 + 1, given.push(next)).0),
            );
        } else if let Some(&n) = places.get(&word(next)) {
            kids.push(n);
        } else {
            begun.push((next, 0));
        }
        while let Some((t, n)) = begun.pop_if(|it| it.1 == len(it.0)) {
            kids.drain(kids.len() - n..)
                .for_each(|k| books::put(&mut code, &[number(made, k)]));
            [aux(t) / PAIR, aux(t) % PAIR]
                .into_iter()
                .skip_while(|&half| half == 0)
                .for_each(|half| books::put(&mut code, &[8 * half + 7]));
            books::put(&mut code, &[8 * u64::from(tag(t)) + 3]);
            places.insert(word(t), 4 * made);
            kids.push(4 * made);
            made += 1;
        }
        let Some((t, n)) = begun.last_mut() else {
            break;
        };
        next = kid(*t, *n);
        *n += 1;
    }
    books::put(&mut code, &[number(made, kids[0])]);
    // (copies have no room to spare)
    Packed {
        given: given.clone(),
        code: code.clone(),
    }
}
