// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why a body has no levels.

use base::Name;
use limits::Limit;
use statements::{Level, LevelVariable};
use types::Generics;

#[derive(Drop)]
pub enum Error {
    /// Two types meet here, with these levels in one position.
    Differ(Level, Level),
    /// This item needs one of its arguments to have this trait at the first level, not the second.
    BoundDiffers(Name, Name, Level, Level),
    /// This item needs one of its levels, which is the second here, to be at least the first.
    TooLow(Name, Level, Level),
    /// This item needs the logic's level to be at least this.
    AboveLogic(Name, Level),
    /// A level adds more than a header can hold.
    TooLarge,
    Reached(Limit),
    /// An earlier pass gave a body that doesn't fit its items.
    IllFormed,
}

impl Error {
    /// `generics` are the function's.
    pub fn message(&self, generics: &Generics) -> String {
        match self {
            Error::Differ(one, other) => format!(
                "these types have to have the same level, but one has {} and the other has {}",
                spell(one, generics),
                spell(other, generics)
            ),
            Error::BoundDiffers(item, of, wanted, given) => format!(
                "`{}` needs `{}` at level {}, and gets it at {}, so write the same level in both, or name the logic's level with `logic`",
                item.as_str(),
                of.as_str(),
                spell(wanted, generics),
                spell(given, generics)
            ),
            Error::TooLow(item, least, given) => format!(
                "`{}` needs a level of at least {}, and is given {}",
                item.as_str(),
                spell(least, generics),
                spell(given, generics)
            ),
            Error::AboveLogic(item, least) => format!(
                "`{}` needs the logic's level to be at least {}, so write a lower level here, or bound the logic's level",
                item.as_str(),
                spell(least, generics)
            ),
            Error::TooLarge => format!("this level is above {}", limits::MAX_LEVEL_OFFSET),
            Error::Reached(limit) => String::from(limit.message()),
            Error::IllFormed => String::from(
                "internal error: a body doesn't fit its items' levels",
            ),
        }
    }
}

fn spell(level: &Level, generics: &Generics) -> String {
    let mut parts = Vec::new();
    if level.constant() > 0 || level.terms().is_empty() {
        parts.push(format!("{}", level.constant()));
    }
    for &(variable, added) in level.terms() {
        let name = match variable {
            LevelVariable::Further(index) if let Some(it) = generics.levels().get(index as usize) =>
                it.name().as_str(),
            LevelVariable::Logic => generics.level().map_or("𝓁", |it| it.as_str()),
            _ => "_",
        };
        parts.push(if added == 0 {
            String::from(name)
        } else {
            format!("{name} + {added}")
        });
    }

    match parts.as_slice() {
        [only] => format!("`{only}`"),
        all => format!("`max({})`", all.join(", ")),
    }
}
