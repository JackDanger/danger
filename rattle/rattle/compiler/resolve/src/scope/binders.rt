// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The function types and bounds that the type being resolved is inside.
//!
//! A level is a count of those. Closing one forgets all that is above its level, so no lifetime
//! outlasts its binder.

ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::terms::shift_lifetime;
use base::{SmallVec, checked};
use std::marker::Model;
use types::Lifetime;

#[derive(Drop)]
pub(crate) struct Binders<'a> {
    level: u32,
    declared: SmallVec<Declared<'a>>,
    arrows: SmallVec<Arrow>,
    mentions: SmallVec<Mention>,
    ghost invariant: {
        All (λ it. it.level ≤ level) declared
          × All (λ it. it.level ≤ level) arrows
          × All (λ it. (it.level ≤ it.signature) × (it.signature ≤ level)) mentions
    },
}

impl<'a> Model for Binders<'a> {
    ghost Value = { ℕ };

    ghost Binders = {
        λ level declared arrows mentions. level
    };
}

#[derive(Clone, Copy)]
struct Declared<'a> {
    level: u32,
    index: u32,
    name: &'a str,
}

/// A binder that is a signature, as `fn(..) -> R` is.
#[derive(Clone, Copy)]
struct Arrow {
    level: u32,
    is_in_result: bool,
}

/// A signature's first use of a lifetime. The item's own signature is at level 0.
#[derive(Clone, Copy)]
struct Mention {
    signature: u32,
    is_in_result: bool,
    level: u32,
    /// As it is written at that level.
    lifetime: Lifetime,
}

impl<'a> Binders<'a> {
    pub(super) fn new() -> Self {
        Binders {
            level: 0,
            declared: SmallVec::new(),
            arrows: SmallVec::new(),
            mentions: SmallVec::new(),
        }
    }

    pub(super) fn clear(&mut self) {
        self.declared.truncate(0);
        self.arrows.truncate(0);
        self.mentions.truncate(0);
        self.level = 0;
    }

    pub(super) fn is_empty(&self) -> bool {
        self.level == 0
    }

    /// Gives the level outside it.
    pub(super) fn open(&mut self) -> Result<u32, Error> {
        let outside = self.level;
        if outside == u32::MAX {
            return Err(Error::TypeTooLarge);
        }
        self.level = outside + 1;
        Ok(outside)
    }

    /// Returns how many lifetimes it binds.
    pub(super) fn close(&mut self, outside: u32) -> u32 {
        let declared = declared_up_to(self.declared.as_slice(), outside);
        let count = checked::to_u32(self.declared.len() - declared.len());
        self.declared = declared;
        self.arrows = arrows_up_to(self.arrows.as_slice(), outside);
        self.mentions = mentions_up_to(self.mentions.as_slice(), outside);
        self.level = outside;
        count
    }

    /// The innermost binder is a signature, whose inputs or result come next.
    pub(super) fn start_arrow(&mut self, is_in_result: bool) {
        let level = self.level;
        self.arrows.push(Arrow {
            level,
            is_in_result,
        });
    }

    pub(super) fn forget_mentions(&mut self) {
        self.mentions.truncate(0);
    }

    /// Adds a lifetime to the innermost binder.
    pub(super) fn declare(&mut self, name: &'a str) {
        self.declare_at(self.level, name);
    }

    pub(super) fn has(&self, name: &str) -> bool {
        self.find(name).is_some()
    }

    pub(super) fn mention_bound(&mut self, name: &str) -> Option<Lifetime> {
        let (level, index) = self.find(name)?;
        Some(self.mention(level, Lifetime::HigherRanked { depth: 0, index }))
    }

    pub(super) fn mention_free(&mut self, lifetime: Lifetime) {
        self.mention(0, lifetime);
    }

    /// It is `None` in the item's own signature.
    pub(super) fn mention_elided(&mut self) -> Result<Option<Lifetime>, Error> {
        let Some(arrow) = self.innermost() else {
            return Ok(None);
        };
        if !arrow.is_in_result {
            let lifetime = self.declare_at(arrow.level, "_");
            return Ok(Some(self.mention(arrow.level, lifetime)));
        }
        match self.only_input(arrow.level) {
            Some(lifetime) => Ok(Some(lifetime)),
            None => Err(Error::MissingLifetime),
        }
    }

    /// The lifetime in a signature's inputs, if they have exactly one.
    pub(super) fn only_input(&self, signature: u32) -> Option<Lifetime> {
        let mut only = None;
        for it in self.mentions.as_slice() {
            if it.signature == signature && !it.is_in_result {
                if only.is_some() {
                    return None;
                }
                only = Some(shift_lifetime(it.lifetime, self.level - it.level, 0));
            }
        }
        only
    }

    fn innermost(&self) -> Option<Arrow>
        ensures { IfSome result (λ it. it.level ≤ self.now) }
    {
        let arrows = self.arrows.as_slice();
        if arrows.is_empty() {
            return None;
        }
        Some(arrows[arrows.len() - 1])
    }

    fn find(&self, name: &str) -> Option<(u32, u32)>
        ensures { IfSome result (λ it. it.0 ≤ self.now) }
    {
        for it in self.declared.as_slice() {
            if it.name == name {
                return Some((it.level, it.index));
            }
        }
        None
    }

    fn declare_at(&mut self, level: u32, name: &'a str) -> Lifetime
        requires { level ≤ self.old }
        ensures { self.new ≡ self.old }
    {
        let index = count_at(self.declared.as_slice(), level);
        self.declared.push(Declared { level, index, name });
        Lifetime::HigherRanked { depth: 0, index }
    }

    /// Gives it as it is written here. One from a `for<..>` inside a signature isn't that signature's.
    fn mention(&mut self, level: u32, lifetime: Lifetime) -> Lifetime
        requires { level ≤ self.old }
    {
        let here = shift_lifetime(lifetime, self.level - level, 0);
        let (signature, is_in_result) = match self.innermost() {
            Some(it) => (it.level, it.is_in_result),
            None => (0, false),
        };
        let mention = Mention {
            signature,
            is_in_result,
            level,
            lifetime,
        };
        if level <= signature && !is_among(self.mentions.as_slice(), mention) {
            self.mentions.push(mention);
        }
        here
    }
}

fn is_among(all: &[Mention], one: Mention) -> bool {
    for it in all {
        if it.signature == one.signature && it.level == one.level && it.lifetime == one.lifetime {
            return true;
        }
    }
    false
}

fn count_at(all: &[Declared<'_>], level: u32) -> u32 {
    checked::to_u32(all.iter().filter(|it| it.level == level).count())
}

fn declared_up_to<'a>(all: &[Declared<'a>], level: u32) -> SmallVec<Declared<'a>>
    ensures levels { All (λ it. it.level ≤ level) result }
    ensures fewer { length result ≤ length all.now }
{
    let mut kept = SmallVec::new();
    for index in 0..all.len() {
        let it = &all[index];
        if it.level <= level {
            kept.push(Declared {
                level: it.level,
                index: it.index,
                name: it.name,
            });
        }
    }
    kept
}

fn arrows_up_to(all: &[Arrow], level: u32) -> SmallVec<Arrow>
    ensures { All (λ it. it.level ≤ level) result }
{
    let mut kept = SmallVec::new();
    for &it in all {
        if it.level <= level {
            kept.push(it);
        }
    }
    kept
}

fn mentions_up_to(all: &[Mention], level: u32) -> SmallVec<Mention>
    requires { All (λ it. it.level ≤ it.signature) all.now }
    ensures { All (λ it. (it.level ≤ it.signature) × (it.signature ≤ level)) result }
{
    let mut kept = SmallVec::new();
    for &it in all {
        if it.signature <= level {
            kept.push(it);
        }
    }
    kept
}
