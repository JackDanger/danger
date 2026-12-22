// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The levels at which a function with further levels is used.
//!
//! Its goals hold at any levels, and each goal numbers the lists of levels at which it uses one callee
//! from 0. A program uses finitely many instances, whose numbers are the same in every crate.

use antt::Term;
use base::{ItemId, checked};
use limits::MAX_LEVELS;
use types::{Generics, HeadRef, Level, TypeRef};

/// A function's further levels, each of which is the logic's level or a number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Instance {
    /// A byte for each level, which is 0 for the logic's, and otherwise one more than the number.
    number: u64,
}

impl Instance {
    /// Each level is the logic's. A function with no further levels has just this one.
    pub const LOGIC: Instance = Instance { number: 0 };

    pub fn from_number(number: u64) -> Self {
        Instance { number }
    }

    pub fn number(self) -> u64 {
        self.number
    }

    pub fn levels(self, count: usize) -> Vec<Level> {
        let (mut levels, mut rest) = (Vec::new(), self.number);
        for _ in 0..count {
            let byte = (rest % 256) as u32;
            let number = byte.checked_sub(1).and_then(|it| Level::number(it));
            levels.push(number.unwrap_or(Level::LOGIC));
            rest /= 256;
        }
        levels
    }

    /// The instance of a callee that a function uses at these levels, when it is this instance itself. It
    /// is `None` if a level is above the logic's, or too large.
    pub fn of_callee(self, levels: &[Level]) -> Option<Instance> {
        let own: Vec<Option<Level>> = self
            .levels(MAX_LEVELS as usize)
            .into_iter()
            .map(|it| Some(it))
            .collect();

        let mut number: u64 = 0;
        for level in levels.iter().rev() {
            let level = level.at(&own, None)?;
            let byte = match level.above_logic() {
                None => level.constant().checked_add(1)?,
                // No level is above the logic's, so whatever cites this one bounds the logic's by its number.
                Some(0) => 0,
                Some(_) => return None,
            };
            number = number.checked_mul(256)?.checked_add(u64::from(byte))?;
        }
        Some(Instance { number })
    }
}

/// That a function uses an item at these levels, which may name the function's own.
#[derive(Clone, Drop)]
pub struct Asked {
    pub item: ItemId,
    pub levels: Vec<Level>,
}

/// Whether an item's bounds let each of its further levels be the logic's.
pub(crate) fn fits_at_logic(generics: &Generics) -> bool {
    let fits = |bound: Level| Instance::LOGIC.of_callee(&[bound]).is_some();
    fits(generics.least_level()) && generics.levels().iter().all(|it| fits(it.least()))
}

/// Each further level as low as its bound allows.
pub(crate) fn least_instance(generics: &Generics) -> Option<Instance> {
    let mut earlier = Vec::new();
    for it in generics.levels() {
        earlier.push(it.least().at(&earlier, None));
    }
    let levels = earlier.into_iter().collect::<Option<Vec<Level>>>()?;
    let instance = Instance::LOGIC.of_callee(&levels)?;
    instance.of_callee(&[generics.least_level()])?;
    Some(instance)
}

pub fn names_a_parameter(levels: &[Level]) -> bool {
    let names = |level: &Level| (0..MAX_LEVELS).any(|it| level.above_declared(it).is_some());
    levels.iter().any(names)
}

/// Those of a struct or an enum in a header.
pub(crate) fn levels_of(ty: TypeRef<'_>) -> Vec<Level> {
    let HeadRef::Named(named) = ty.head_ref() else {
        return Vec::new();
    };
    let count = checked::to_u32(named.item().generics().levels().len());
    (0..count).map(|it| ty.level(it)).collect()
}

/// A global at these levels, or else at those that it shares with the definition that cites it.
pub fn at_levels(global: Term, levels: &[Level]) -> Term {
    global.at_levels(
        levels
            .iter()
            .map(|it| statements::quote_written_level(*it))
            .collect(),
    )
}
