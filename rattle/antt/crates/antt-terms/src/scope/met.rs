// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The marks that the walk keeps by node: a node that is met twice is walked once for each place.

use super::*;
use crate::store::FixedState;
use crate::syntax::Block;
use std::collections::{HashMap, HashSet};

/// What the walk knows of a node: four bits, and above them a bound on its free indices.
#[derive(Clone, Copy, Default)]
struct Mark(u32);

impl Mark {
    const MET: u32 = 1;
    const TWICE: u32 = 2;
    /// It has passed over term variables alone, at a place for a term or in an argument; at a place for a type or a pretype.
    const PASSED: [u32; 2] = [4, 8];
    const FAR: u32 = u32::MAX >> 4;

    /// Every free index is below this.
    fn reach(self) -> u32 {
        match self.0 >> 4 {
            Mark::FAR => u32::MAX,
            reach => reach,
        }
    }
}

#[derive(Default)]
pub(crate) struct Met {
    on: bool,
    /// The marks of the nodes from `first` on, and those of the others.
    first: u32,
    near: Vec<Mark>,
    far: HashMap<TmId, Mark, FixedState>,
    /// The nodes that have passed over variables of other classes too, each with what it saw of its context ([`Seen`]), and whether as a pretype.
    /// (The word comes first: the hash spreads what comes last too little.)
    passed: HashSet<(u64, TmId, u32, u32, bool), FixedState>,
    passed_under: HashSet<(TmId, u32, bool), FixedState>,
    /// [`Reach::named`] of those, as it was at the first such pass
    named: HashMap<TmId, u64, FixedState>,
    binders: u32,
    passes: u32,
}

impl Met {
    /// From now on nodes are marked, and none is yet. Most are expected in `block`.
    pub(crate) fn begin(&mut self, block: Block) {
        let len = block.len().min(1 << 22);
        let mut near = crate::store::table::vec_with_room(len);
        near.resize(len, Mark::default());
        *self = Met {
            on: true,
            first: block.end - len as u32,
            near,
            ..Met::default()
        };
    }

    fn mark_mut(&mut self, t: TmId) -> &mut Mark {
        match (self.near).get_mut(t.index().wrapping_sub(self.first) as usize) {
            Some(mark) => mark,
            None => {
                crate::store::table::room_in_map(&mut self.far);
                self.far.entry(t).or_default()
            }
        }
    }

    /// A number that no other binder of this task's walks has.
    pub(super) fn binder(&mut self) -> u32 {
        self.binders = crate::store::table::next_id(self.binders as usize + 1);
        self.binders
    }

    /// The walk meets `t` in `sc`, at a place for a term or in an argument, or with `lax` for a type or a pretype. Its reach, if it has passed where that shows that it passes here.
    pub(super) fn meet(&mut self, t: TmId, sc: &Scope<'_, '_>, lax: bool) -> Option<Reach> {
        if !self.on {
            return None;
        }
        let mark = self.mark_mut(t);
        let was = *mark;
        mark.0 |= Mark::MET | (was.0 & Mark::MET) << 1;
        let bound = was.reach();
        if bound <= sc.terms {
            let passed = was.0 & (Mark::PASSED[0] | Mark::PASSED[usize::from(lax)]) != 0;
            let named = !u64::MAX.checked_shl(bound).unwrap_or(0);
            return passed.then_some(Reach { bound, named });
        }
        let named = *self.named.get(&t)?;
        let reach = Reach { bound, named };
        let passed = match sc.seen(reach) {
            Seen::Others(root, depth, word) => self.passed.contains(&(word, t, root, depth, lax)),
            Seen::Under(binder) => self.passed_under.contains(&(t, binder, lax)),
        };
        passed.then_some(reach)
    }

    /// `t`, which was met so, has passed. The bytes to charge: 32 a pass, wherever the mark lies, and 64 more if it is listed by what it names, a thousand at a time.
    pub(super) fn pass(&mut self, t: TmId, sc: &Scope<'_, '_>, lax: bool, reach: Reach) -> u64 {
        if !self.on {
            return 0;
        }
        let mark = self.mark_mut(t);
        mark.0 = mark.0 & 15 | reach.bound.min(Mark::FAR) << 4;
        let bound = mark.reach();
        if bound <= sc.terms {
            mark.0 |= Mark::PASSED[usize::from(lax)];
        } else if mark.0 & Mark::TWICE != 0 {
            crate::store::table::room_in_map(&mut self.named);
            let named = *self.named.entry(t).or_insert(reach.named);
            match sc.seen(Reach { bound, named }) {
                Seen::Others(root, depth, word) => {
                    crate::store::table::room_in_set(&mut self.passed);
                    self.passed.insert((word, t, root, depth, lax));
                    self.passes += 2;
                }
                Seen::Under(binder) => {
                    crate::store::table::room_in_set(&mut self.passed_under);
                    self.passed_under.insert((t, binder, lax));
                }
            }
        }
        let all = self.passes + 1;
        self.passes = all % 1024;
        u64::from(all / 1024) * (32 << 10)
    }
}
