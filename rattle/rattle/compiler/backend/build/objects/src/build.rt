// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One try at an object, on any number of threads.

ghost { from Rattle.objects.specs.Positions use HaveBelow };
ghost { from RattleLemmas.Results use IfOk };

use crate::claims::{Claims, Own};
use crate::emitted::{Emitted, Output};
use crate::worker::Worker;
use crate::{Scope, emitter, linking, shelves};
use base::ItemId;
use codegen::BuildError;
use limits::SPECIALIZED_ITEMS_PER_TASK;
use pool::Pool;
use specializer::{Library, Policy, Queue, take_tasks};

/// What the threads share.
#[derive(Drop)]
pub struct Build<'a> {
    pub crate_id: ItemId,
    pub library: &'a Library<'a, 'a>,
    pub scope: Scope,
    pub policy: Policy,
    pub is_staged: bool,
    pub claims: Claims<'a>,
    pub queue: Queue<Own<'a>>,
}

impl<'a> Build<'a> {
    pub fn run(&self, pool: &Pool) -> Result<Output, BuildError> {
        self.run_on(pool.threads(), pool)
    }

    pub fn run_on(&self, count: usize, pool: &Pool) -> Result<Output, BuildError> {
        let threads = vec![(); count];
        let mut all = Output::new();
        for outcome in pool.map(&threads, |_thread| self.portion()) {
            all.append(outcome?);
        }
        Ok(all)
    }

    fn portion(&self) -> Result<Output, BuildError> {
        let Some(first) = self.queue.enter() else {
            return Ok(Output::new());
        };
        let (library, claims) = (self.library, &self.claims);
        let mut worker = Worker::new(
            self.crate_id,
            library,
            self.scope,
            self.policy,
            claims,
            self.is_staged,
        );
        take_tasks(&mut worker, first, &self.queue);
        worker.finish()
    }

    /// Gives a thunk, a recipe and a descriptor to each function that more than calls lead to.
    pub fn complete(
        &self,
        roots: &[ItemId],
        emitted: &mut [Emitted],
        pool: &Pool,
    ) -> Result<(), BuildError> {
        let linked = linked_among(self.library, roots);
        let exported: &[ItemId] = match self.scope {
            Scope::Program => &linked,
            Scope::Crate => &[],
        };
        let pointees = &linking::take_pointees(exported, emitted, pool);
        'tasks: for outcome in pool.map(
            &parallel::cuts(pointees.len(), SPECIALIZED_ITEMS_PER_TASK),
            |cut|
                requires { cut.now.end ≤ length pointees.now }
                ensures { (count : ℕ) → HaveBelow count pointees.now → IfOk result (HaveBelow count) }
            { emitter::complete(self.library, self.scope, self.policy, pointees, *cut) },
        ) {
            'functions: for (position, definitions) in outcome? {
                emitted[position].definitions = definitions;
            }
        }
        Ok(())
    }
}

/// Those that a crate below may have declared, and so may point to.
fn linked_among(library: &Library<'_, '_>, roots: &[ItemId]) -> Vec<ItemId> {
    let mut linked = Vec::new();
    for &id in roots {
        if library
            .own_function(id)
            .is_some_and(|it| shelves::is_linked(it.name))
        {
            linked.push(id);
        }
    }
    linked
}
