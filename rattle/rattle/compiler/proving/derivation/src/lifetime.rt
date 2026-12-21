// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lifetimes. Equal ones have the same handle.

ghost { from Rattle.derivation.specs.Handles.Tables use HasLifetime, IsLifetimeEntry };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use base::{Id, IdVec};
use borrowck::{Atom, LocalLifetime};
use stack::Stack;
use std::marker::Model;

/// It ends with the first of its atoms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lifetime(u32);

/// A lifetime as a step has it. Later loans come first, and parameters last.
pub type Atoms = Vec<Atom>;

impl Lifetime {
    /// The one with no atoms.
    pub const STATIC: Lifetime = Lifetime(0);
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(crate) parts: Option<(Atom, Lifetime)>,
    /// The entry before it that begins with the same atom.
    earlier: Option<Lifetime>,
}

#[derive(Drop)]
pub struct Lifetimes {
    entries: IdVec<Entry, Entry>,
    /// By local lifetime, as far as any has been met. All the parameters share one more.
    latest: Vec<Option<Lifetime>>,
    ghost invariant: {
        All (IsLifetimeEntry (length entries)) entries
          × All (λ latest. IfSome latest (HasLifetime (length entries))) latest
    },
}

impl Model for Lifetimes {
    ghost Value = { ℕ };

    ghost Lifetimes = {
        λ entries latest. length entries
    };
}

impl Lifetimes {
    #[inline]
    pub(crate) fn at(&self, lifetime: Lifetime) -> &Entry
        requires { HasLifetime self.now lifetime }
        ensures { IsLifetimeEntry self.now result.now }
    {
        self.entries.at(Id::new(lifetime.0))
    }

    pub(crate) fn atoms(&self, lifetime: Lifetime) -> Atoms
        requires { HasLifetime self.now lifetime }
    {
        let (mut all, mut rest) = (Vec::new(), lifetime);
        while let Some((atom, others)) = self.at(rest).parts {
            all.push(atom);
            rest = others;
        }
        all
    }

    pub(crate) fn mentions(&self, lifetime: Lifetime, local: LocalLifetime) -> bool
        requires { HasLifetime self.now lifetime }
    {
        let mut rest = lifetime;
        while let Some((atom, others)) = self.at(rest).parts {
            if atom == Atom::Local(local) {
                return true;
            }
            rest = others;
        }
        false
    }

    pub(crate) fn new() -> Self
        ensures { 0 < result }
    {
        Lifetimes {
            entries: IdVec::from_vec(vec![Entry {
                parts: None,
                earlier: None
            }]),
            latest: Vec::new(),
        }
    }

    /// The atom has to come before all those of `rest`.
    pub(crate) fn meet(&mut self, atom: Atom, rest: Lifetime) -> Lifetime
        requires { HasLifetime self.old rest }
        ensures grows { self.old ≤ self.new }
        ensures lifetime { HasLifetime self.new result }
    {
        let key = match atom {
            Atom::Call | Atom::Reaches(_) | Atom::Parameter(_) => 0,
            Atom::Local(local) => local.index() as usize + 1,
        };
        if key >= self.latest.len() {
            self.latest.resize(key + 1, None);
        }

        let earlier = self.latest[key];
        let mut next = earlier;
        while let Some(known) = next {
            let entry = *self.at(known);
            if let Some((first, others)) = entry.parts
                && first == atom
                && others == rest
            {
                return known;
            }
            next = entry.earlier;
        }

        let added = Lifetime(
            self.entries
                .push(Entry {
                    parts: Some((atom, rest)),
                    earlier,
                })
                .index(),
        );
        self.latest[key] = Some(added);
        added
    }

    pub(crate) fn without(&mut self, lifetime: Lifetime, local: LocalLifetime) -> Lifetime
        requires { HasLifetime self.old lifetime }
        ensures grows { self.old ≤ self.new }
        ensures lifetime { HasLifetime self.new result }
    {
        let (mut kept, mut rest) = (Stack::new(), lifetime);
        while let Some((atom, others)) = self.at(rest).parts {
            if atom != Atom::Local(local) {
                kept.push(atom);
            }
            rest = others;
        }
        while let Some(atom) = kept.pop() {
            rest = self.meet(atom, rest);
        }
        rest
    }
}
