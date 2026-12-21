// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Leaves groups to a further search where the tables have no room for all.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::sink::merged::facts::CROSSING;
use crate::sink::merged::rows::ROW;
use crate::sink::merged::{GROUPS, Tables};
use mid::{Func, LaneSet};

/// How often the search starts again from half of the blocks.
const HALVINGS: u32 = 8;

impl Tables {
    /// A full table cuts families short, and a loop with half of its lines in lanes is slow.
    pub fn find_with_room(&mut self, f: &Func, set: &LaneSet, from_stores: bool)
        requires { Good f.now }
    {
        self.left_some = false;
        let mut seeded = f.nblocks;
        for _halving in 0..HALVINGS {
            self.survey(f);
            if !from_stores {
                self.find(f, set, false, seeded);
            }
            self.find(f, set, true, seeded);
            if self.ngroups < GROUPS - ROW || seeded == 1 {
                return;
            }
            seeded = seeded - seeded / 2;
            self.left_some = true;
        }
    }

    /// Counts, at the root of each family, its groups that cross blocks.
    fn count_crossing(&mut self) {
        for g in 0..self.ngroups {
            self.groups[g % GROUPS].parent = self.root((g % GROUPS) as u16);
            self.groups[g % GROUPS].crossing = 0;
        }
        for g in 0..self.ngroups {
            let group = self.groups[g % GROUPS];
            if group.crosses && !group.is_dropped {
                let root = &mut self.groups[group.parent as usize % GROUPS];
                root.crossing = root.crossing.saturating_add(1);
            }
        }
    }

    /// The first of the families that fit the room and gain most.
    fn best_within(&self, room: u16) -> Option<usize> {
        let (mut found, mut most) = (None, i64::MIN);
        for g in 0..self.ngroups {
            let root = self.groups[g % GROUPS];
            if root.crossing > 0 && root.crossing <= room && root.gain > most {
                (found, most) = (Some(g), root.gain);
            }
        }
        found
    }

    /// Drops families unless the facts that cross blocks have room. Returns whether it dropped any.
    pub fn drop_past_room(&mut self) -> bool {
        if self.number() {
            return false;
        }
        self.count_crossing();
        let mut room = CROSSING as u16;
        for _family in 0..CROSSING {
            if let Some(kept) = self.best_within(room) {
                room = room.saturating_sub(self.groups[kept % GROUPS].crossing);
                self.groups[kept % GROUPS].crossing = 0;
            }
        }
        for g in 0..self.ngroups {
            let group = self.groups[g % GROUPS];
            if !group.is_dropped && self.groups[group.parent as usize % GROUPS].crossing > 0 {
                self.drop_group((g % GROUPS) as u16);
            }
        }
        self.left_some = true;
        true
    }
}
