// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds lines by a hash of some of their parts.

use crate::listing::{Line, NONE, mix};

/// The parts of a line that are compared.
#[derive(Clone, Copy)]
pub enum Likeness {
    Whole,
    KeyAndResult,
    KeyAndOperands,
    Result,
    KindAndOperands,
    BlockAndKey,
    BlockAndKind,
    /// Its block and its key, if it is the first there.
    StartOfBlock,
    /// Its key, and those of the lines on either side.
    Neighborhood,
    Key,
}

impl Likeness {
    /// `None` if the line lacks those parts.
    pub fn hash(self, lines: &[Line], at: usize) -> Option<u64> {
        let line = &lines[at];
        let (kind, writes, block) = (line.kind as u64, line.writes as u64, line.block as u64);

        match self {
            Likeness::Whole => Some(line.hash()),
            Likeness::KeyAndResult if line.writes != NONE => Some(mix(line.key, writes)),
            Likeness::KeyAndOperands if line.reads[0] != NONE => Some(mix(
                line.hash_of_reads(),
                line.key,
            )),
            Likeness::Result if line.writes != NONE => Some(mix(0, writes)),
            Likeness::KindAndOperands if line.reads[0] != NONE => Some(mix(
                line.hash_of_reads(),
                kind,
            )),
            Likeness::BlockAndKey if line.block != NONE => Some(mix(line.key, block)),
            Likeness::BlockAndKind if line.block != NONE && line.kind.is_distinctive() => Some(mix(
                kind, block,
            )),
            Likeness::StartOfBlock if at == 0 || lines[at - 1].block != line.block => Some(mix(
                line.key, block,
            )),
            Likeness::Neighborhood if at > 0 && at + 1 < lines.len() => {
                Some(mix(mix(lines[at - 1].key, line.key), lines[at + 1].key))
            }
            Likeness::Key => Some(line.key),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Found {
    Nothing,
    /// The first of one or more lines, which all have one frame.
    Line(u32),
    /// The first of several, which don't.
    Ambiguous(u32),
}

/// The hashes are already mixed, and a function is indexed hundreds of times, so this is no `HashMap`.
pub struct Index {
    slots: Vec<(u64, Found)>,
}

impl Index {
    pub fn new(lines: &[Line], likeness: Likeness) -> Index {
        let size = (2 * lines.len() + 1).next_power_of_two();
        let mut index = Index {
            slots: vec![(0, Found::Nothing); size],
        };

        for at in 0..lines.len() {
            let Some(hash) = likeness.hash(lines, at) else {
                continue;
            };
            let slot = index.slot(hash);
            let is_elsewhere = |other: u32| lines[other as usize].frame != lines[at].frame;
            let found = match index.slots[slot].1 {
                Found::Nothing => Found::Line(at as u32),
                Found::Line(first) if is_elsewhere(first) => Found::Ambiguous(first),
                found => found,
            };
            index.slots[slot] = (hash, found);
        }
        index
    }

    pub fn find(&self, hash: u64) -> Found {
        self.slots[self.slot(hash)].1
    }

    fn slot(&self, hash: u64) -> usize {
        let mask = self.slots.len() - 1;
        let mut slot = (hash >> 32) as usize & mask;
        while self.slots[slot].0 != hash && !matches!(self.slots[slot].1, Found::Nothing) {
            slot = (slot + 1) & mask;
        }
        slot
    }
}
