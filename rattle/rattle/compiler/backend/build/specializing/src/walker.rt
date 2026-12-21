// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A worker, with the session that gives it code.

ghost { from Rattle.specializing.specs.Internal.Walking use IsNext, WorksOn };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::claims::Claims;
use crate::offers::Offers;
use crate::reach::Scope;
use crate::worker::Worker;
use base::{ItemId, Name};
use codegen::have_values;
use mir::PackedFunction;
use specializer::{Instance, Library, Policy, Session, Taken};

#[derive(Drop)]
pub(crate) struct Walker<'a> {
    pub(crate) session: Session<'a>,
    pub(crate) worker: Worker,
    /// A function of which a copy is called, and is too large to write.
    pub(crate) too_large: Option<Name>,
    offers: &'a Offers,
}

impl<'a> Walker<'a> {
    ghost { from Rattle.specializer.specs.Library use IsLibrary };
    ghost { from Rattle.specializer.specs.Session use handed_by };
    ghost {
      from Rattle.specializing.specs.Internal.Walking use Finishes, Gives, IsWalking, KeepsWalking
    };
    ghost { from RattleLemmas.Options use IfSome, MatchOption };
    ghost { from RattleDenotation.Program use Program };
    ghost { from RattleLanguage.Target use x86_64 };

    pub(crate) fn new<level l>(
        crate_id: ItemId,
        library: &'a Library<'a, 'a>,
        policy: Policy,
        offers: &'a Offers,
    ) -> Self
    where
        l >= 1,
        logic l
        ensures {
            (program : Program)
            → program.declarations.target ≡ x86_64
            → program.declarations.limits ≡ library.now.limits
            → IsLibrary library.now
            → IsWalking result program
        }
    {
        Walker {
            session: Session::new(crate_id, library, policy),
            worker: Worker::new(),
            too_large: None,
            offers,
        }
    }

    /// Says whether the function has a new version.
    pub(crate) fn specialize<level l>(&mut self, id: ItemId, name: &Name) -> bool
    where
        l >= 1,
        logic l
        ensures keeps { KeepsWalking self.old self.new }
        ensures made { IsTrue result → 0 < length self.new.worker.made }
    {
        let is_offered = self.offers.has(id, None);
        write_function(&mut self.session, &mut self.worker, id, name, is_offered)
    }

    /// Takes an instance that a version calls or exposes, and makes it unless another walker has
    /// claimed it.
    pub(crate) fn instantiate<level l>(
        &mut self,
        scope: &Scope,
        claims: &Claims,
        named: &mut Vec<ItemId>,
    ) -> Option<Taken>
    where
        l >= 1,
        logic l
        ensures keeps { KeepsWalking self.old self.new }
        ensures is_done { result ≡ None → Finishes self.old self.new }
    {
        let is_exposed = self.queue_exposed();
        let Some((instance, description)) = self.next() else {
            return None;
        };
        declare_if(is_exposed, instance.id, &description, scope, named);
        if !claims.make(instance.id) {
            self.set_aside();
            return Some(Taken::Left);
        }

        named.push(instance.id);
        let earlier = self.session.waiting();
        let name = self.session.origins().unwrap().generic.name;
        let is_offered = self.offers.has(instance.generic, Some(&description));
        let (session, worker) = (&mut self.session, &mut self.worker);
        let is_written = write_instance(session, worker, instance, name, description, is_offered);
        note_unless(is_written, name, &mut self.too_large);
        Some(Taken::Made(instance.id, earlier))
    }

    /// Another walker makes its version. This only queues the instances that it calls.
    pub(crate) fn pass_function<level l>(&mut self, id: ItemId)
    where
        l >= 1,
        logic l
        ensures { KeepsWalking self.old self.new }
    {
        let is_offered = self.offers.has(id, None);
        pass_function(&mut self.session, &mut self.worker, id, is_offered);
    }

    /// The same for an instance, if it was set aside.
    pub(crate) fn pass_instance<level l>(&mut self, id: ItemId)
    where
        l >= 1,
        logic l
        ensures { KeepsWalking self.old self.new }
    {
        if self.recall(id) {
            let next = self.next();
            self.pass_next(is_among(self.offers, &next));
        }
    }

    fn pass_next<level l>(&mut self, is_offered: bool)
    where
        l >= 1,
        logic l
        ensures { KeepsWalking self.old self.new }
    {
        pass_instance(&mut self.session, &mut self.worker, is_offered);
    }

    fn set_aside<level l>(&mut self)
    where
        l >= 1,
        logic l
        ensures { KeepsWalking self.old self.new }
    {
        self.session.set_aside();
    }

    fn recall<level l>(&mut self, id: ItemId) -> bool
    where
        l >= 1,
        logic l
        ensures { KeepsWalking self.old self.new }
    {
        self.session.recall(id)
    }

    /// Says whether the next instance is to be declared.
    fn queue_exposed<level l>(&mut self) -> bool
    where
        l >= 1,
        logic l
        ensures { KeepsWalking self.old self.new }
    {
        let is_exposed = self.session.next_exposed().is_some();
        self.session.queue();
        is_exposed
    }

    /// An instance that a version calls. Some walker has to make it.
    fn next<level l>(&mut self) -> Option<(Instance, PackedFunction)>
    where
        l >= 1,
        logic l
        ensures keeps { KeepsWalking self.old self.new }
        ensures gives { MatchOption result (Finishes self.old self.new) (Gives self.old self.new) }
        ensures handed { IfSome result λ it. handed_by self.new.session ≡ Some it.0 }
    {
        let instance = self.session.next_instance()?;
        let description = self.session.describe().unwrap();
        self.worker.called.push((instance.id, description.clone()));
        Some((instance, description))
    }
}

/// The link makes the descriptor from what the description names.
fn declare_if(
    is_exposed: bool,
    id: ItemId,
    description: &PackedFunction,
    scope: &Scope,
    named: &mut Vec<ItemId>,
) {
    let call = description.get();
    if is_exposed && have_values(&call.generics) {
        scope.declare(id);
        pruning::add_function(call, named);
    }
}

fn write_function<level l>(
    session: &mut Session<'_>,
    worker: &mut Worker,
    id: ItemId,
    name: &Name,
    is_offered: bool,
) -> bool
where
    l >= 1,
    logic l
    ensures works { WorksOn (session.old, worker.old) (session.new, worker.new) λ _. Unit }
    ensures made { IsTrue result → 0 < length worker.new.made }
{
    match session.function(id) {
        Ok(mut written) => {
            worker.add(&mut written, id, name, None, id, is_offered);
            true
        }
        Err(_idle) => false,
    }
}

/// Says whether the copy could be written.
fn write_instance<level l>(
    session: &mut Session<'_>,
    worker: &mut Worker,
    instance: Instance,
    name: &Name,
    description: PackedFunction,
    is_offered: bool,
) -> bool
where
    l >= 1,
    logic l
    ensures {
        WorksOn
          (session.old, worker.old)
          (session.new, worker.new)
          (IsNext session.old instance description)
    }
{
    match session.write() {
        Ok(mut written) => {
            worker.add(
                &mut written,
                instance.id,
                name,
                Some(description),
                instance.generic,
                is_offered,
            );
            true
        }
        Err(_idle) => false,
    }
}

fn pass_function<level l>(
    session: &mut Session<'_>,
    worker: &mut Worker,
    id: ItemId,
    is_offered: bool,
)
where
    l >= 1,
    logic l
    ensures { WorksOn (session.old, worker.old) (session.new, worker.new) λ _. Unit }
{
    match session.function(id) {
        Ok(mut written) => worker.pass(&mut written, is_offered),
        Err(_idle) => {}
    }
}

/// The walker that claimed it reports a copy that is too large.
fn pass_instance<level l>(session: &mut Session<'_>, worker: &mut Worker, is_offered: bool)
where
    l >= 1,
    logic l
    ensures { WorksOn (session.old, worker.old) (session.new, worker.new) λ _. Unit }
{
    match session.write() {
        Ok(mut written) => worker.pass(&mut written, is_offered),
        Err(_idle) => {}
    }
}

fn is_among(offers: &Offers, next: &Option<(Instance, PackedFunction)>) -> bool {
    match next {
        Some((instance, description)) => offers.has(instance.generic, Some(description)),
        None => false,
    }
}

fn note_unless(is_written: bool, name: &Name, too_large: &mut Option<Name>) {
    if !is_written {
        *too_large = Some(name.clone());
    }
}
