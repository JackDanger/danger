// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the threads make.

use crate::claims::Described;
use crate::linking::{add_targets, symbols_in};
use base::ItemId;
use fallback::Fallback;
use mir::PackedFunction;
use object::{Code, Contents, Declaration, Definition, Symbol};
use specializer::Use;

/// One item's or instance's part of the object.
#[derive(Drop)]
pub struct Emitted {
    pub id: ItemId,
    pub definitions: Vec<Definition>,
    /// Whether it is code that isn't shared.
    pub is_hot: bool,
    /// Only the link's tables may refer to a declared instance.
    pub is_declared: bool,
    /// The items' symbols that it refers to.
    pub symbols: Vec<(ItemId, Symbol)>,
    /// It stands in for the definitions until some symbol shows that more than calls lead here.
    pub bare: Option<Box<Bare>>,
}

/// A function that has no thunk, recipe or descriptor yet.
#[derive(Drop)]
pub struct Bare {
    pub(crate) id: ItemId,
    pub(crate) declared: Declaration,
    pub(crate) header: PackedFunction,
    pub(crate) code: Code,
}

impl Bare {
    pub fn into_definition(self) -> Definition {
        let Bare { declared, code, .. } = self;
        Definition::new(declared, Contents::Code(code))
    }
}

impl Emitted {
    pub(crate) fn new(id: ItemId, mut definitions: Vec<Definition>, is_hot: bool) -> Self {
        definitions.shrink_to_fit();
        let symbols = symbols_in(&definitions);
        Self {
            id,
            definitions,
            is_hot,
            is_declared: false,
            symbols,
            bare: None,
        }
    }

    pub(crate) fn of_bare(bare: Bare) -> Self {
        let mut symbols = Vec::new();
        add_targets(bare.code.relocations(), &mut symbols);
        Self {
            id: bare.id,
            definitions: Vec::new(),
            is_hot: true,
            is_declared: false,
            symbols,
            bare: Some(Box::new(bare)),
        }
    }
}

/// What some threads have made.
#[derive(Drop)]
pub struct Output {
    pub emitted: Vec<Emitted>,
    /// If the code is to be kept, each type and impl that it may rely on.
    pub laid_out: Vec<ItemId>,
    pub fallbacks: Vec<Fallback>,
    /// If the code is to be kept, the instances that were made.
    pub described: Vec<(ItemId, Described)>,
    /// In that case the fallbacks are here, with what each was noted for.
    pub noted: Vec<(ItemId, Vec<Fallback>)>,
    /// The crate's plain functions that a caller may inline, also in that case.
    pub small: Vec<ItemId>,
    /// What has been looked into, by code and by statics' trips.
    pub uses: Vec<Use>,
    pub uses_by_statics: Vec<Use>,
}

impl Output {
    pub fn new() -> Self {
        Output {
            emitted: Vec::new(),
            laid_out: Vec::new(),
            fallbacks: Vec::new(),
            described: Vec::new(),
            noted: Vec::new(),
            small: Vec::new(),
            uses: Vec::new(),
            uses_by_statics: Vec::new(),
        }
    }

    pub fn append(&mut self, mut other: Output) {
        self.emitted.append(&mut other.emitted);
        self.laid_out.append(&mut other.laid_out);
        self.fallbacks.append(&mut other.fallbacks);
        self.described.append(&mut other.described);
        self.noted.append(&mut other.noted);
        self.small.append(&mut other.small);
        self.uses.append(&mut other.uses);
        self.uses_by_statics.append(&mut other.uses_by_statics);
    }
}
