// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The record of the declarations that one piece lays out.

ghost { from Rattle.codegen.specs.Internal.Maps use EntriesMeet, HasAt };

use crate::declarations::{Declared, copy};
use crate::{Declarations, Named};
use base::ItemId;
use layout::{Item, Items};
use limits::CompilationConfig;
use mir::PackedDeclaration;
use std::collections::HashMap;

/// Lists the declarations that it gives out.
#[derive(Drop)]
pub(crate) struct Reader<'a> {
    declarations: &'a Declarations,
    limits: CompilationConfig,
    read: Vec<&'a Declared>,
    positions: HashMap<u64, usize>,
    ghost finds: {
        EntriesMeet (λ id position. HasAt read position λ it. it.now.id ≡ id) positions
    },
}

impl<'a> Reader<'a> {
    ghost { from Rattle.codegen.specs.Internal.Reading use ReadsMore, named_in, read_by };
    ghost { from RattleLemmas.Options use IfSome };
    ghost { from std.List use map };
    ghost { from RattleTables.Table use IsIn };

    #[never_panics]
    pub(crate) fn new(declarations: &'a Declarations) -> Self {
        Reader {
            declarations,
            limits: declarations.limits(),
            read: Vec::new(),
            positions: HashMap::new(),
        }
    }

    #[never_panics]
    pub(crate) fn assumed(&self) -> Vec<Named<PackedDeclaration>>
        ensures { result ≡ (read_by self.now).declarations }
    {
        Self::copy_all(self.read.as_slice())
    }

    #[never_panics]
    fn copy_all(read: &[&Declared]) -> Vec<Named<PackedDeclaration>>
        ensures { result ≡ map named_in read.now }
    {
        let mut copies = Vec::with_capacity(read.len());
        for it in read {
            copies.push(copy(it.named()));
        }
        copies
    }

    #[total]
    pub(crate) fn assumed_limits(&self) -> CompilationConfig
        ensures { result ≡ (read_by self.now).limits }
    {
        self.limits
    }

    #[total]
    fn find_read(&self, id: ItemId) -> Option<&'a Declared>
        ensures is_read { IfSome result (λ it. IsIn it self.now.read) }
        ensures has_id { IfSome result (λ it. it.now.id ≡ id) }
    {
        let position = self.positions.get(&id.to_bits())?;
        Some(self.read[*position])
    }

    #[total]
    fn find(&mut self, id: ItemId) -> Option<&'a Declared>
        ensures reads { ReadsMore self.old self.new }
        ensures is_read { IfSome result (λ it. IsIn it self.new.read) }
        ensures has_id { IfSome result (λ it. it.now.id ≡ id) }
    {
        if let Some(found) = self.find_read(id) {
            return Some(found);
        }

        let declarations: &'a Declarations = self.declarations;
        let found = declarations.find(id)?;
        self.positions.insert(id.to_bits(), self.read.len());
        self.read.push(found);
        Some(found)
    }
}

impl<'a> Items<'a> for Reader<'a> {
    ghost { from Rattle.codegen.specs.Internal.Reading use reading_source };

    ghost source = { reading_source };

    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'a Item> {
        let found = self.find(id)?;
        Some(found.item())
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.limits
    }
}
