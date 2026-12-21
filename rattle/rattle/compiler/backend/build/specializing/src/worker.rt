// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes the new versions of functions, and of the instances that those call.

use crate::share::Entry;
use base::{ItemId, Name};
use codegen::{Named, has_few_terms};
use flat::Backend;
use mir::PackedFunction;
use specializer::Written;

/// A changed function, before it is defined.
#[derive(Drop)]
pub(crate) struct Made {
    pub(crate) shown: Named<PackedFunction>,
    pub(crate) description: Option<PackedFunction>,
    pub(crate) origin: ItemId,
    /// Without it, `shown` is left to compile.
    pub(crate) code: Option<object::Code>,
}

#[derive(Drop)]
pub(crate) struct Worker {
    pub(crate) backend: Backend,
    pub(crate) made: Vec<Made>,
    pub(crate) called: Vec<Entry>,
}

impl Worker {
    ghost { from Rattle.specializer.specs.Handles use SameCode };
    ghost { from Rattle.specializing.specs.Internal.Working use Adds, Compiles, KeepsCode, bench };
    ghost { from RattleLemmas.Options use IfSome };

    pub(crate) fn new() -> Self
        ensures { (result.made ≡ []) × (result.called ≡ []) }
    {
        Worker {
            backend: Backend::new(),
            made: Vec::new(),
            called: Vec::new(),
        }
    }

    pub(crate) fn add<level l>(
        &mut self,
        written: &mut Written<'_, '_>,
        id: ItemId,
        name: &Name,
        description: Option<PackedFunction>,
        origin: ItemId,
        is_offered: bool,
    )
    where
        l >= 1,
        logic l
        ensures same { SameCode written.old written.new }
        ensures adds {
            Adds
              (bench written.old self.old)
              (bench written.new self.new)
              id description origin written.old.code
        }
        ensures made { 0 < length self.new.made }
    {
        let (item, compiled) = self.compile(written, is_offered);
        self.made.push(Made {
            shown: Named::new(id, name.clone(), item),
            description,
            origin,
            code: compiled,
        });
    }

    /// Reads the code as `add` does, so that the same instances are queued, and keeps nothing.
    pub(crate) fn pass<level l>(&mut self, written: &mut Written<'_, '_>, is_offered: bool)
    where
        l >= 1,
        logic l
        ensures same { SameCode written.old written.new }
        ensures keeps { KeepsCode (bench written.old self.old) (bench written.new self.new) }
    {
        self.compile(written, is_offered);
    }

    fn compile<level l>(
        &mut self,
        written: &mut Written<'_, '_>,
        is_offered: bool,
    ) -> (PackedFunction, Option<object::Code>)
    where
        l >= 1,
        logic l
        ensures same { SameCode written.old written.new }
        ensures keeps { KeepsCode (bench written.old self.old) (bench written.new self.new) }
        ensures compiles {
            Compiles
              (bench written.old self.old)
              (bench written.new self.new)
              written.old.code result.0 result.1
        }
    {
        if let Some((summary, bytes)) = self.compile_directly(written, is_offered) {
            return (summary, Some(bytes));
        }
        (written.pack(), None)
    }

    /// Not code that needs tables, that `flat` declines, or that another generator is offered.
    fn compile_directly<level l>(
        &mut self,
        written: &mut Written<'_, '_>,
        is_offered: bool,
    ) -> Option<(PackedFunction, object::Code)>
    where
        l >= 1,
        logic l
        ensures same { SameCode written.old written.new }
        ensures keeps { KeepsCode (bench written.old self.old) (bench written.new self.new) }
        ensures compiles {
            IfSome result λ it.
              Compiles
                (bench written.old self.old)
                (bench written.new self.new)
                written.old.code it.0
                (Some it.1)
        }
    {
        let summary = written.summary()?;
        if is_offered | !has_few_terms(&summary.get()) {
            return None;
        }
        let bytes = self.backend.compile_code(written)?;
        Some((summary, bytes))
    }
}
