// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! TRUSTED, and safe: the lasting nodes of a session, in which all its threads look before they make one.
//! The proof assumes that an answer is no tree or one that was added. That it is the right one is tested.

use super::{NONE, T, hint, raw};
use std::sync::{Arc, Mutex, PoisonError};

const SHARDS: usize = if cfg!(miri) { 4 } else { 1 << 12 };
const RECENT: usize = SHARDS;

/// A clone has the same nodes. The default is that of a heap which looks in none.
#[derive(Clone, Default)]
pub struct Pool {
    shards: Arc<[Mutex<Shard>]>,
    /// this heap's last answers, which take no lock
    recent: Vec<Slot>,
}

/// 16 bits of a node's hash, and the node.
#[derive(Clone, Copy)]
#[repr(C, packed)]
struct Slot(u16, T);

/// A node is in the first free slot from the place that its 16 bits give.
#[derive(Default)]
struct Shard {
    slots: Box<[Slot]>,
    count: usize,
}

fn free(count: usize) -> Vec<Slot> {
    let mut all = Vec::new();
    all.try_reserve_exact(count)
        .unwrap_or_else(|_| hint::no_room());
    all.resize(count, Slot(0, raw::leaf(NONE, 0, 0)));
    all
}

impl Pool {
    pub fn open() -> Pool {
        Pool {
            shards: (0..SHARDS).map(|_| Mutex::default()).collect(),
            recent: free(RECENT),
        }
    }
}

impl Shard {
    /// The first slot that is free or wanted.
    #[inline(always)]
    fn slot(&mut self, hash: u16, wanted: impl Fn(Slot) -> bool) -> &mut Slot {
        let mut at = (usize::from(hash) * self.slots.len()) >> 16;
        while raw::tag(self.slots[at].1) != NONE && !wanted(self.slots[at]) {
            at = if at + 1 == self.slots.len() {
                0
            } else {
                at + 1
            };
        }
        &mut self.slots[at]
    }

    #[cold]
    fn grow(&mut self) {
        let old = std::mem::replace(&mut self.slots, free(self.count * 7 / 4 + 8).into());
        old.iter()
            .filter(|it| raw::tag(it.1) != NONE)
            .for_each(|it| *self.slot(it.0, |_| false) = *it);
    }
}

/// The pool's node with these parts. If it has none, `new` is added and is the answer. Pass `none()` as `new` to look without adding.
pub fn share(p: &mut Pool, new: T, tag: u8, aux: u64, kids: &[T]) -> T {
    let key = hint::node_key(0, tag, aux, kids);
    let (hash, at) = ((key >> 48) as u16, (key >> 32) as usize);
    let wanted = |it: Slot| it.0 == hash && super::is(it.1, tag, aux, kids);
    let recent = &mut p.recent[at % RECENT];
    if !wanted(*recent) {
        let shard = &mut *p.shards[at % SHARDS]
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if 5 * shard.count >= 4 * shard.slots.len() {
            shard.grow();
        }
        let slot = shard.slot(hash, wanted);
        if raw::tag(slot.1) != NONE {
            *recent = *slot;
        } else if raw::tag(new) != NONE {
            (*slot, *recent) = (Slot(hash, new), Slot(hash, new));
            shard.count += 1;
        } else {
            return new;
        }
    }
    recent.1
}
