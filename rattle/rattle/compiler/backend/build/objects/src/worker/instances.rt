// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims the instances that wait, and makes those that are this thread's.

ghost { from Rattle.specializer.specs.Session use handed_by };

use super::Worker;
use crate::claims::{Identity, Own, Usage};
use codegen::BuildError;
use mir::PackedFunction;
use specializer::{Instance, Session, Taken};

impl<'c, 'a> Worker<'c, 'a> {
    pub(super) fn add_instance(
        &mut self,
        found: &mut Vec<Own<'a>>,
    ) -> Result<Option<Taken>, BuildError> {
        let is_exposed = self.queue_exposed();
        let Some(instance) = self.session.next_instance() else {
            return Ok(None);
        };
        if !self.claim(instance, is_exposed)? {
            self.session.set_aside();
            return Ok(Some(Taken::Left));
        }

        let earlier = self.session.waiting();
        self.make_instance(instance, is_exposed, false, found)?;
        Ok(Some(Taken::Made(instance.id, earlier)))
    }

    pub(super) fn claim(&mut self, instance: Instance, is_exposed: bool) -> Result<bool, BuildError>
        requires { handed_by self.old.session ≡ Some instance }
        ensures { handed_by self.new.session ≡ Some instance }
    {
        let identity = if self.claims.has_one_source {
            Identity::Number(instance.number())
        } else {
            Identity::Description(description_in(&mut self.session))
        };
        let usage = if is_exposed {
            self.claims.note_declared();
            Usage::Declared
        } else {
            Usage::Called
        };
        let is_own = self
            .emitter
            .claim(instance.id, usage, identity, self.claims)?;
        if is_own && self.claims.keeps() {
            let described = (usage, description_in(&mut self.session));
            self.described.push((instance.id, described));
        }
        Ok(is_own)
    }

    pub(super) fn make_instance(
        &mut self,
        instance: Instance,
        is_exposed: bool,
        is_kept: bool,
        found: &mut Vec<Own<'a>>,
    ) -> Result<(), BuildError>
        requires { handed_by self.old.session ≡ Some instance }
    {
        let description = if is_exposed {
            Some(description_in(&mut self.session))
        } else {
            None
        };
        let code = self
            .emitter
            .instance(instance, is_exposed, is_kept, &mut self.session)?;
        self.keep(code, found);
        if let Some(description) = description {
            let declared = self.emitter.declare_copy(instance.id, &description)?;
            let (id, identity) = (declared.id, Identity::Declaration);
            self.emitter
                .claim(id, Usage::Declared, identity, self.claims)?;
            self.keep(declared, found);
        }
        Ok(())
    }

    /// Says whether the next instance is to be declared.
    pub(super) fn queue_exposed(&mut self) -> bool {
        let is_exposed = self.session.next_exposed().is_some();
        self.session.queue();
        is_exposed
    }
}

fn description_in(session: &mut Session<'_>) -> PackedFunction
    requires { (instance : _) × (handed_by session.old ≡ Some instance) }
    ensures { handed_by session.new ≡ handed_by session.old }
{
    session.describe().unwrap()
}
