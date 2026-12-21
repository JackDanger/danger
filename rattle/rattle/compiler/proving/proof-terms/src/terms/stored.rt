// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How the arena keeps a term. A slot owns a share of each slot and each text that it mentions.

ghost { from Rattle.proof_terms.specs.Internal.Keys use same_keys };
ghost { from RattleLemmas.Tests use ◌==◌ };

use std::marker::Model;
use crate::certificate::known::Entry;
use crate::terms::expr::{Binder, Braces, Expr, Field, Hole, Node};
use crate::terms::repeats::Extent;
use crate::terms::rows::{Key, mix};
use base::{ItemId, ItemPath};
use std::sync::Arc;
use types::Level;

/// What a `Word` points to.
#[derive(Clone, Drop)]
pub(crate) struct Spelled {
    number: u32,
    text: Arc<String>,
}

impl PartialEq for Spelled {
    ghost eq = { λ a b. a.number == b.number };

    ghost laws = { same_keys λ (it : Self). it.number };

    #[total]
    fn eq(&self, other: &Self) -> bool {
        self.number == other.number
    }
}

impl Spelled {
    pub(super) fn new(number: u32, text: &str) -> Self {
        Spelled {
            number,
            text: Arc::new(String::from(text)),
        }
    }

    pub(crate) fn number(&self) -> u32 {
        self.number
    }

    pub(crate) fn as_str(&self) -> &str {
        self.text.as_str()
    }
}

impl Key<Spelled> for &str {
    fn hash(&self) -> u64 {
        let mut hash = 0;
        for byte in self.as_bytes() {
            hash = mix(hash, *byte as u64);
        }
        hash
    }

    fn is_of(&self, row: &Spelled) -> bool {
        *self == row.as_str()
    }
}

/// What a `ModuleRef` points to.
#[derive(Clone, Drop)]
pub(crate) struct Module {
    id: u64,
    path: Arc<ItemPath>,
}

impl PartialEq for Module {
    ghost eq = { λ a b. a.id == b.id };

    ghost laws = { same_keys λ (it : Self). it.id };

    #[total]
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Module {
    pub(super) fn new(path: &ItemPath) -> Self {
        Module {
            id: path.id().to_bits(),
            path: Arc::new(path.clone()),
        }
    }

    pub(super) fn path(&self) -> &ItemPath {
        &self.path
    }
}

impl Key<Module> for ItemId {
    fn hash(&self) -> u64 {
        mix(0, self.to_bits())
    }

    fn is_of(&self, row: &Module) -> bool {
        self.to_bits() == row.id
    }
}

/// What a `LevelList` points to.
#[derive(Clone, Drop)]
pub(crate) struct Listed {
    number: u32,
    levels: Arc<Vec<Level>>,
}

impl PartialEq for Listed {
    ghost eq = { λ a b. a.number == b.number };

    ghost laws = { same_keys λ (it : Self). it.number };

    #[total]
    fn eq(&self, other: &Self) -> bool {
        self.number == other.number
    }
}

impl Listed {
    pub(super) fn new(number: u32, levels: &[Level]) -> Self {
        Listed {
            number,
            levels: Arc::new(levels.to_vec()),
        }
    }

    pub(crate) fn as_slice(&self) -> &[Level] {
        self.levels.as_slice()
    }
}

impl Key<Listed> for &[Level] {
    fn hash(&self) -> u64 {
        let mut hash = 0;
        for level in self.iter() {
            hash = mix(hash, 1 + level.constant() as u64);
        }
        hash
    }

    fn is_of(&self, row: &Listed) -> bool {
        *self == row.as_slice()
    }
}

/// A `Binder`.
#[derive(Drop)]
struct Named {
    name: Spelled,
    number: u32,
}

impl Named {
    fn new(binder: Binder<'_>) -> Self {
        Named {
            name: Spelled::clone(binder.name),
            number: binder.number,
        }
    }

    fn binder(&self) -> Binder<'_> {
        Binder {
            name: &self.name,
            number: self.number,
        }
    }
}

/// What an `Expr` points to. Equal terms have the same number.
#[derive(Clone, Drop)]
pub(crate) struct Part {
    pub(super) number: u32,
    pub(super) extent: Extent,
    slot: Arc<Slot>,
}

impl PartialEq for Part {
    ghost eq = { λ a b. a.number == b.number };

    ghost laws = { same_keys λ (it : Self). it.number };

    #[total]
    fn eq(&self, other: &Self) -> bool {
        self.number == other.number
    }
}

impl Part {
    pub(super) fn new(number: u32, node: Node<'_>) -> Self {
        Part {
            number,
            extent: Extent::of(node),
            slot: Arc::new(Slot::Of(Stored::new(node))),
        }
    }

    pub(crate) fn number(&self) -> u32 {
        self.number
    }

    pub(super) fn node(&self) -> Node<'_> {
        self.slot.node()
    }
}

/// A derived drop would overflow the stack on a deeply nested term. It is an enum so that a contract
/// can name the fields of `Part`.
enum Slot {
    Of(Stored),
}

/// A `Node`.
#[derive(Drop)]
enum Stored {
    Global(Module, Spelled),
    GlobalAt(Module, Spelled, Listed),
    UniverseAt(Level),
    LevelNumber(Level),
    Number(u64),
    WideNumber(types::WideBits),
    Universe(u32),
    UniverseAboveLevel(u32),
    UniverseOfBody,
    OwnUniverse,
    UniverseAboveBothLevels,
    Bound(Named),
    Apply(Part, Part),
    Lambda(Named, Part),
    Pi(Named, Part, Part),
    InstancePi(Named, Part, Part),
    Pair(Part, Part),
    Project(Part, Spelled),
    EmptyRecord(Braces),
    Record(Braces, Named, Part, Part),
    Opened(Part),
    Cases(Module, Part),
    Let(Named, Part, Part),
    LetInstance(Part, Part),
    Snippet(Spelled, u32, u32, Spelled),
    Given(Named, Part, Part),
    Hole(Hole),
    HigherRanked(u32, u32),
    Entry(u32, Named),
    Part(u32, Named, Named),
    LemmaProof(u32, Part),
}

impl Drop for Slot {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        self.let_go(&mut pending);
        while let Some(mut slot) = pending.pop() {
            slot.let_go(&mut pending);
        }
    }
}

fn release(part: Part, pending: &mut Vec<Slot>) {
    let Part { slot, .. } = part;
    if let Some(last_use) = Arc::into_inner(slot) {
        pending.push(last_use);
    }
}

pub(super) fn share(expr: Expr<'_>) -> Part {
    Part {
        number: expr.number,
        extent: expr.extent,
        slot: expr.slot.clone(),
    }
}

impl Slot {
    fn node(&self) -> Node<'_> {
        let Slot::Of(node) = self;
        node.node()
    }

    /// Adds each part that nothing else has to `pending`.
    fn let_go(&mut self, pending: &mut Vec<Slot>) {
        let Slot::Of(node) = self;
        match std::mem::replace(node, Stored::OwnUniverse) {
            Stored::Apply(a, b)
            | Stored::Pi(_, a, b)
            | Stored::InstancePi(_, a, b)
            | Stored::Pair(a, b)
            | Stored::Record(_, _, a, b)
            | Stored::Let(_, a, b)
            | Stored::LetInstance(a, b)
            | Stored::Given(_, a, b) => {
                release(a, pending);
                release(b, pending);
            }
            Stored::Lambda(_, a)
            | Stored::Project(a, _)
            | Stored::Opened(a)
            | Stored::Cases(_, a)
            | Stored::LemmaProof(_, a) => release(a, pending),
            Stored::Global(_, _)
            | Stored::GlobalAt(_, _, _)
            | Stored::UniverseAt(_)
            | Stored::LevelNumber(_)
            | Stored::Number(_)
            | Stored::WideNumber(_)
            | Stored::Universe(_)
            | Stored::UniverseAboveLevel(_)
            | Stored::UniverseOfBody
            | Stored::OwnUniverse
            | Stored::UniverseAboveBothLevels
            | Stored::Bound(_)
            | Stored::EmptyRecord(_)
            | Stored::Snippet(_, _, _, _)
            | Stored::Hole(_)
            | Stored::HigherRanked(_, _)
            | Stored::Entry(_, _)
            | Stored::Part(_, _, _) => {}
        }
    }
}

impl Stored {
    fn new(node: Node<'_>) -> Self {
        match node {
            Node::Global(module, name) => Stored::Global(
                Module::clone(module),
                Spelled::clone(name),
            ),
            Node::GlobalAt(module, name, levels) => Stored::GlobalAt(
                Module::clone(module),
                Spelled::clone(name),
                Listed::clone(levels),
            ),
            Node::UniverseAt(level) => Stored::UniverseAt(level),
            Node::LevelNumber(level) => Stored::LevelNumber(level),
            Node::Number(value) => Stored::Number(value),
            Node::WideNumber(value) => Stored::WideNumber(value),
            Node::Universe(level) => Stored::Universe(level),
            Node::UniverseAboveLevel(steps) => Stored::UniverseAboveLevel(steps),
            Node::UniverseOfBody => Stored::UniverseOfBody,
            Node::OwnUniverse => Stored::OwnUniverse,
            Node::UniverseAboveBothLevels => Stored::UniverseAboveBothLevels,
            Node::Bound(binder) => Stored::Bound(Named::new(binder)),
            Node::Apply(a, b) => Stored::Apply(share(a), share(b)),
            Node::Lambda(binder, a) => Stored::Lambda(Named::new(binder), share(a)),
            Node::Pi(binder, a, b) => Stored::Pi(Named::new(binder), share(a), share(b)),
            Node::InstancePi(binder, a, b) => Stored::InstancePi(
                Named::new(binder),
                share(a),
                share(b),
            ),
            Node::Pair(a, b) => Stored::Pair(share(a), share(b)),
            Node::Project(a, name) => Stored::Project(share(a), Spelled::clone(name)),
            Node::Record(braces, None) => Stored::EmptyRecord(braces),
            Node::Record(braces, Some(it)) => Stored::Record(
                braces,
                Named::new(it.binder),
                share(it.value),
                share(it.rest),
            ),
            Node::Opened(a) => Stored::Opened(share(a)),
            Node::Cases(module, a) => Stored::Cases(Module::clone(module), share(a)),
            Node::Let(binder, a, b) => Stored::Let(Named::new(binder), share(a), share(b)),
            Node::LetInstance(a, b) => Stored::LetInstance(share(a), share(b)),
            Node::Snippet(text, file, start, level) => Stored::Snippet(
                Spelled::clone(text),
                file,
                start,
                Spelled::clone(level),
            ),
            Node::Given(binder, a, b) => Stored::Given(Named::new(binder), share(a), share(b)),
            Node::Hole(hole) => Stored::Hole(hole),
            Node::HigherRanked(depth, index) => Stored::HigherRanked(depth, index),
            Node::Known(entry, None) => Stored::Entry(entry.number, Named::new(entry.binder)),
            Node::Known(entry, Some(part)) => Stored::Part(
                entry.number,
                Named::new(entry.binder),
                Named::new(part),
            ),
            Node::LemmaProof(first, a) => Stored::LemmaProof(first, share(a)),
        }
    }

    fn node(&self) -> Node<'_> {
        match self {
            Stored::Global(module, name) => Node::Global(module, name),
            Stored::GlobalAt(module, name, levels) => Node::GlobalAt(module, name, levels),
            Stored::UniverseAt(level) => Node::UniverseAt(*level),
            Stored::LevelNumber(level) => Node::LevelNumber(*level),
            Stored::Number(value) => Node::Number(*value),
            Stored::WideNumber(value) => Node::WideNumber(*value),
            Stored::Universe(level) => Node::Universe(*level),
            Stored::UniverseAboveLevel(steps) => Node::UniverseAboveLevel(*steps),
            Stored::UniverseOfBody => Node::UniverseOfBody,
            Stored::OwnUniverse => Node::OwnUniverse,
            Stored::UniverseAboveBothLevels => Node::UniverseAboveBothLevels,
            Stored::Bound(named) => Node::Bound(named.binder()),
            Stored::Apply(a, b) => Node::Apply(a, b),
            Stored::Lambda(named, a) => Node::Lambda(named.binder(), a),
            Stored::Pi(named, a, b) => Node::Pi(named.binder(), a, b),
            Stored::InstancePi(named, a, b) => Node::InstancePi(named.binder(), a, b),
            Stored::Pair(a, b) => Node::Pair(a, b),
            Stored::Project(a, name) => Node::Project(a, name),
            Stored::EmptyRecord(braces) => Node::Record(*braces, None),
            Stored::Record(braces, named, value, rest) => Node::Record(
                *braces,
                Some(Field {
                    binder: named.binder(),
                    value,
                    rest,
                }),
            ),
            Stored::Opened(a) => Node::Opened(a),
            Stored::Cases(module, a) => Node::Cases(module, a),
            Stored::Let(named, a, b) => Node::Let(named.binder(), a, b),
            Stored::LetInstance(a, b) => Node::LetInstance(a, b),
            Stored::Snippet(text, file, start, level) => Node::Snippet(text, *file, *start, level),
            Stored::Given(named, a, b) => Node::Given(named.binder(), a, b),
            Stored::Hole(hole) => Node::Hole(*hole),
            Stored::HigherRanked(depth, index) => Node::HigherRanked(*depth, *index),
            Stored::Entry(number, named) => Node::Known(entry(*number, named), None),
            Stored::Part(number, named, part) => Node::Known(
                entry(*number, named),
                Some(part.binder()),
            ),
            Stored::LemmaProof(first, a) => Node::LemmaProof(*first, a),
        }
    }
}

fn entry(number: u32, named: &Named) -> Entry<'_> {
    Entry {
        number,
        binder: named.binder(),
    }
}

fn hash_of(kind: u64, numbers: &[u32]) -> u64 {
    let mut hash = mix(0, kind);
    for number in numbers {
        hash = mix(hash, *number as u64);
    }
    hash
}

impl Key<u32> for Binder<'_> {
    fn hash(&self) -> u64 {
        mix(0, self.number as u64)
    }

    fn is_of(&self, row: &u32) -> bool {
        self.number == *row
    }
}

impl Key<Part> for Node<'_> {
    fn hash(&self) -> u64 {
        match *self {
            Node::Global(module, name) => mix(hash_of(1, &[name.number]), module.id),
            Node::GlobalAt(module, name, levels) => mix(
                hash_of(28, &[name.number, levels.number]),
                module.id,
            ),
            Node::UniverseAt(level) => hash_of(29, &[level.constant()]),
            Node::LevelNumber(level) => hash_of(30, &[level.constant()]),
            Node::Number(value) => mix(hash_of(2, &[]), value),
            Node::WideNumber(value) => mix(hash_of(3, &[]), (value.get() % 0x1_0000_0000) as u64),
            Node::Universe(level) => hash_of(4, &[level]),
            Node::UniverseAboveLevel(steps) => hash_of(5, &[steps]),
            Node::UniverseOfBody => hash_of(25, &[]),
            Node::OwnUniverse => hash_of(26, &[]),
            Node::UniverseAboveBothLevels => hash_of(27, &[]),
            Node::Bound(it) => hash_of(6, &[it.name.number, it.number]),
            Node::Apply(a, b) => hash_of(7, &[a.number, b.number]),
            Node::Lambda(it, a) => hash_of(8, &[it.name.number, it.number, a.number]),
            Node::Pi(it, a, b) => hash_of(9, &[it.name.number, it.number, a.number, b.number]),
            Node::InstancePi(it, a, b) => hash_of(
                10,
                &[it.name.number, it.number, a.number, b.number],
            ),
            Node::Pair(a, b) => hash_of(11, &[a.number, b.number]),
            Node::Project(a, name) => hash_of(12, &[a.number, name.number]),
            Node::Record(braces, None) => hash_of(13, &[braces as u32]),
            Node::Record(_, Some(it)) => hash_of(
                14,
                &[
                    it.binder.name.number,
                    it.binder.number,
                    it.value.number,
                    it.rest.number,
                ],
            ),
            Node::Opened(a) => hash_of(15, &[a.number]),
            Node::Cases(_, a) => hash_of(31, &[a.number]),
            Node::Let(it, a, b) => hash_of(16, &[it.name.number, it.number, a.number, b.number]),
            Node::LetInstance(a, b) => hash_of(17, &[a.number, b.number]),
            Node::Snippet(text, file, start, _) => hash_of(18, &[text.number, file, start]),
            Node::Given(it, a, b) => hash_of(19, &[it.name.number, it.number, a.number, b.number]),
            Node::Hole(hole) => hash_of(20, &[hole.0]),
            Node::HigherRanked(depth, index) => hash_of(21, &[depth, index]),
            Node::Known(it, None) => hash_of(22, &[it.number, it.binder.number]),
            Node::Known(it, Some(part)) => hash_of(23, &[it.number, it.binder.number, part.number]),
            Node::LemmaProof(first, a) => hash_of(24, &[first, a.number]),
        }
    }

    fn is_of(&self, row: &Part) -> bool {
        *self == row.node()
    }
}

/// It recurs through an `Arc`, so without this no clause could have it in its signature. None reads it.
impl Model for Slot {
    ghost Value = { Unit };
    ghost Of = { λ _. tt };
    ghost any = { tt };
}
