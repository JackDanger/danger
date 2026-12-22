// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the trait solver has found for entries with no unknown, so that it needn't search again.

ghost { from Rattle.types.specs.Ranges use count };
ghost { from Rattle.types.specs.Table use HasAny };

use super::Inference;
use crate::Ty;
use base::ItemId;

/// Names a solver. Solvers don't share answers, since they may assume different bounds.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Asker(u64);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Topic {
    /// The witness of a trait, found with no goal left.
    WitnessAtOnce(ItemId),
    /// The same, found by solving goals.
    WitnessByGoals(ItemId),
    /// The impl of a trait at this other argument.
    ImplAt(ItemId, Ty),
    Part(u32),
    /// That the bounds of a witness's impl hold. The answer is the witness.
    BoundsOfImpl,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Question {
    asker: Asker,
    topic: Topic,
    about: Ty,
}

impl Question {
    pub fn about(self) -> Ty {
        self.about
    }

    /// Another question about the same type.
    pub fn on(self, topic: Topic) -> Question {
        Question { topic, ..self }
    }
}

#[derive(Clone, Copy)]
struct Entry {
    question: Question,
    answer: Ty,
    /// The number of types when it was answered.
    types: u32,
    /// The position of the entry before it in its slot, or `NONE`.
    earlier: usize,
}

/// No list is long enough to have this position.
const NONE: usize = usize::MAX;

/// A hash table whose entries leave in the opposite order, so each slot is a stack of them.
#[derive(Drop)]
pub(super) struct Answers {
    askers: u64,
    entries: Vec<Entry>,
    /// The position of each slot's latest entry, or `NONE`. Their number is 0 or a power of two.
    slots: Vec<usize>,
    ghost has_slots: { length entries ≤ length slots },
}

impl Answers {
    pub(super) fn new() -> Self {
        Answers {
            askers: 0,
            entries: Vec::new(),
            slots: Vec::new(),
        }
    }

    /// Forgets what was found when there were more types than this. A rewind only unsets unknowns
    /// that were set after such a type was made, so no other answer depends on them.
    #[inline]
    pub(super) fn rewind(&mut self, types: u32) {
        while let Some(&last) = self.entries.last()
            && last.types > types
        {
            let slot = slot_of(last.question, self.slots.len());
            self.slots[slot] = last.earlier;
            self.entries.pop();
        }
    }

    #[inline(always)]
    fn get(&self, question: Question) -> Option<Ty> {
        if self.entries.is_empty() {
            return None;
        }
        let mut position = self.slots[slot_of(question, self.slots.len())];
        while let Some(entry) = self.entries.get(position) {
            if entry.question == question {
                return Some(entry.answer);
            }
            position = entry.earlier;
        }
        None
    }

    fn new_asker(&mut self) -> Asker {
        self.askers = self.askers.wrapping_add(1);
        Asker(self.askers)
    }

    fn add(&mut self, question: Question, answer: Ty, types: u32) {
        if self.get(question).is_some() {
            return;
        }
        if self.entries.len() == self.slots.len() {
            self.slots = more_slots(self.entries.as_mut_slice());
        }

        let slot = slot_of(question, self.slots.len());
        let position = self.entries.len();
        self.entries.push(Entry {
            question,
            answer,
            types,
            earlier: self.slots[slot],
        });
        self.slots[slot] = position;
    }
}

#[inline]
fn slot_of(question: Question, count: usize) -> usize
    requires { 0 < count }
    ensures { result < count }
{
    let topic = match question.topic {
        // An id is a hash already, and its high half depends on more of the path.
        Topic::WitnessAtOnce(id) | Topic::WitnessByGoals(id) => id.to_bits().rotate_left(32),
        Topic::ImplAt(id, other) => id.to_bits().rotate_left(32) ^ (u64::from(other.index()) * 5),
        Topic::Part(index) => u64::from(index) * 11,
        Topic::BoundsOfImpl => 3,
    };
    let hash = topic
        .wrapping_add(question.asker.0.wrapping_mul(7))
        .wrapping_add(u64::from(question.about.index()));
    (hash & (count - 1) as u64) as usize
}

/// There are as many entries as slots, and this gives twice as many.
///
/// TODO(slice-bytes): drop the bound on the length, once a goal knows that a slice's bytes fit a `usize`.
#[cold]
fn more_slots(entries: &mut [Entry]) -> Vec<usize>
    requires { length entries.old < 2 ^ 63 }
    ensures slots { length entries.new < length result }
{
    let mut slots = vec![NONE; (entries.len() * 2).max(64)];
    for position in 0..entries.len() {
        let slot = slot_of(entries[position].question, slots.len());
        entries[position].earlier = slots[slot];
        slots[slot] = position;
    }
    slots
}

impl Inference {
    pub fn new_asker(&mut self) -> Asker
        ensures { self.new ≡ self.old }
    {
        self.answers.new_asker()
    }

    /// It is `None` if there is no asker, or the type has an unknown.
    #[inline]
    pub fn question(&mut self, asker: Option<Asker>, topic: Topic, about: Ty) -> Option<Question>
        ensures { self.new ≡ self.old }
    {
        Some(Question {
            asker: asker?,
            topic,
            about: self.settled(about)?,
        })
    }

    pub fn is_answered(&self, question: Question) -> bool {
        self.answers.get(question).is_some()
    }

    /// Answers are shared, so a witness can be far larger as a tree than the search for it was.
    pub fn recall(&self, question: Question) -> Option<Ty>
        ensures { HasAny self.now.table result }
    {
        let answer = self.answers.get(question)?;
        if !self.table.has(answer) {
            return None;
        }
        Some(answer)
    }

    /// Does nothing if the answer has an unknown.
    pub fn remember(&mut self, question: Question, answer: Ty)
        ensures { self.new ≡ self.old }
    {
        if let Some(ty) = self.settled(answer) {
            self.answers.add(question, ty, self.table.len());
        }
    }

    /// The entry that a type stands for, if it has no unknown.
    #[inline(always)]
    pub fn settled(&mut self, ty: Ty) -> Option<Ty>
        ensures { self.new ≡ self.old }
    {
        if !self.table.has(ty) || self.unknown_kind(ty).is_some() {
            return None;
        }
        if !self.is_measured(ty) {
            self.unknowns.measure(&self.table, ty);
        }
        if self.is_measured(ty) {
            Some(self.resolve(ty))
        } else {
            None
        }
    }
}
