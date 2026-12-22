// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sets of things that are numbered from zero, with a bit for each.

ghost { from Rattle.derivation.specs.Handles.Sizes use AreBelow, IsBelow };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use body::{Point, Variable};
use borrowck::LocalLifetime;
use std::marker::{Model, PhantomData};

pub(crate) trait Numbered: Copy {
    ghost number_of: { Self → ℕ };

    fn number(self) -> u32
        ensures { result ≡ number_of self };
}

impl Numbered for Variable {
    ghost number_of = { λ it. it.field-0 };

    fn number(self) -> u32 {
        self.index()
    }
}

impl Numbered for Point {
    ghost number_of = { λ it. it.field-0 };

    fn number(self) -> u32 {
        self.index()
    }
}

impl Numbered for LocalLifetime {
    ghost number_of = { λ it. it.field-0 };

    fn number(self) -> u32 {
        self.index()
    }
}

/// It grows to fit whatever is inserted.
pub(crate) struct Set<T> {
    words: Vec<u64>,
    /// It is above each member.
    end: u64,
    kind: PhantomData<T>,
    ghost invariant: {
        AreBelow words end × (end ≤ 2 ^ 32)
    },
}

/// A derive would bound every parameter.
impl<T> Drop for Set<T> {
    #[total]
    fn drop(&mut self);
}

impl<T> Model for Set<T> {
    ghost Value = { ℕ };

    ghost Set = {
        λ words end kind. end
    };
}

impl<T> Clone for Set<T> {
    ghost { from Rattle.core.specs.Traits.Clone use always };

    ghost is_clone = { λ set clone. clone ≡ set };
    ghost exact = { always };

    fn clone(&self) -> Self {
        Set {
            words: self.words.clone(),
            end: self.end,
            kind: PhantomData,
        }
    }
}

impl<T: Numbered> Set<T> {
    pub(crate) fn new() -> Self
        ensures { result ≡ 0 }
    {
        Set {
            words: Vec::new(),
            end: 0,
            kind: PhantomData,
        }
    }

    #[inline]
    pub(crate) fn contains(&self, member: T) -> bool
        ensures { IsTrue result → T-Numbered.number_of member < self.now }
    {
        let word = member.number() as usize / 64;
        word < self.words.len() && self.words[word] & bit_of(member) != 0
    }

    #[inline]
    pub(crate) fn insert(&mut self, member: T)
        ensures { self.new ≤ max self.old (T-Numbered.number_of member + 1) }
    {
        let word = member.number() as usize / 64;
        make_room(&mut self.words, word);
        self.words[word] |= bit_of(member);
        self.end = self.end.max(member.number() as u64 + 1);
    }

    #[inline]
    pub(crate) fn remove(&mut self, member: T)
        ensures { self.new ≡ self.old }
    {
        let word = member.number() as usize / 64;
        if word < self.words.len() {
            self.words[word] &= !bit_of(member);
        }
    }
}

impl Set<Variable> {
    pub(crate) fn to_vec(&self) -> Vec<Variable>
        ensures { All (λ it. it.field-0 < self.now) result }
    {
        self.difference(&Set::new())
    }

    /// The members that `other` lacks, in order.
    pub(crate) fn difference(&self, other: &Self) -> Vec<Variable>
        ensures { All (λ it. it.field-0 < self.now) result }
    {
        let mut members = Vec::new();
        for word in 0..self.words.len() {
            let bits = without(self.words[word], other.words.get(word));
            self.push_members(word, bits, &mut members);
        }
        members
    }

    #[inline]
    fn push_members(&self, word: usize, bits: u64, members: &mut Vec<Variable>)
        requires bits { IsBelow word bits self.now }
        requires end { self.now ≤ 2 ^ 32 }
        requires members { All (λ it. it.field-0 < self.now) members.old }
        ensures { All (λ it. it.field-0 < self.now) members.new }
    {
        let mut rest = bits;
        while rest > 0 {
            let bit = rest.trailing_zeros();
            members.push(Variable::from_index(word as u32 * 64 + bit));
            rest &= rest - 1;
        }
    }
}

#[inline]
fn make_room(words: &mut Vec<u64>, word: usize)
    requires { word < 2 ^ 32 }
    ensures room { word < length words.new }
    ensures below { (end : ℕ) → AreBelow words.old end → AreBelow words.new end }
{
    if word >= words.len() {
        words.resize(word + 1, 0);
    }
}

#[inline]
fn without(bits: u64, others: Option<&u64>) -> u64
    ensures { (word end : ℕ) → IsBelow word bits end → IsBelow word result end }
{
    match others {
        Some(others) => bits & !*others,
        None => bits,
    }
}

#[inline]
fn bit_of<T: Numbered>(member: T) -> u64
    ensures { result ≡ 2 ^ (T-Numbered.number_of member % 64) }
{
    1 << (member.number() % 64)
}
