// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one thread needs in order to run O3.

#![targets("x86_64-linux")]
#![total(derives)]
#![never_panics]

ghost { from Rattle.o3_graph.specs.Halves use MayLower };
ghost { from Rattle.o3_interface.specs.Compiled use IsCompiled };
ghost { from Rattle.o3_pipeline.specs.Ready use Ready as Ready_ };
ghost { from RattleLemmas.Results use IfOk };

pub mod zeroed;

use base::ItemId;
use fallback::{Cause, Loss};
use layout::Layouts;
use mir::Function;
use o3::{Declined, Options, Tables, causes};
use profile::Profile;
use std::marker::Model;
use std::sync::Arc;
use x64_backend::{Compiled, Signatures};

const GIB: usize = 1 << 30;

#[derive(Drop)]
pub struct Worker {
    tables: Tables,
    options: Options,
    profile: Arc<Profile>,
    ghost invariant: {
        Ready_ tables
    },
}

impl Model for Worker {
    ghost Value = { Unit {0} };

    ghost Worker = {
        λ tables options profile. tt
    };
}

impl Worker {
    pub fn new(tables: Tables, options: Options) -> Worker
        requires { Ready_ tables }
    {
        Worker {
            tables,
            options,
            profile: Arc::new(Profile::none()),
        }
    }

    pub fn follow(&mut self, profile: Arc<Profile>) {
        self.profile = profile;
    }

    /// What the first of them follows.
    pub fn profile_of(workers: &[Worker]) -> Arc<Profile> {
        match workers.first() {
            Some(worker) => Arc::clone(&worker.profile),
            None => Arc::new(Profile::none()),
        }
    }

    /// As many workers as are wanted, or as the limits on addresses leave room for beside the heap.
    pub fn several(wanted: usize) -> Vec<Worker> {
        let mut workers = Vec::new();
        while workers.len() < wanted && has_room() {
            let Some(worker) = Worker::fresh() else {
                break;
            };
            workers.push(worker);
        }
        workers
    }

    /// `None` if there is no room for its tables.
    pub fn fresh() -> Option<Worker> {
        Some(Worker::new(zeroed::tables()?, Options::usual()))
    }

    pub fn compile<'a, level l>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Result<Compiled, Declined>
    where
        l >= 1,
        logic l
        ensures has_shapes { IfOk result λ _. MayLower function.now layouts.now }
        ensures has_bytes { IfOk result λ it. 0 < length it.code.bytes }
        ensures is_compiled {
            IfOk result λ it. IsCompiled id function.now layouts.now signatures.now it.code it.slots
        }
    {
        let (shape, counts) = self.profile.counts(id);
        o3::take_counts(&mut self.tables, shape, counts, self.profile.marks(id));
        o3::compile(
            id,
            function,
            layouts,
            signatures,
            self.options,
            &mut self.tables,
        )
    }

    /// Why `compile` has just declined a function.
    pub fn cause_of(&self, declined: Declined) -> Cause {
        causes::of_decline(declined, &self.tables)
    }

    /// How many values the function that `compile` has just compiled keeps in its frame.
    pub fn spilled(&self) -> u32 {
        self.tables.passes.spilled()
    }

    /// What the function that `compile` has just compiled lost in `simplify`, and why.
    pub fn unsimplified(&self) -> Option<(Loss, Cause)> {
        causes::of_plain_code(&self.tables)
    }
}

/// Whether a worker's tables would leave the heap 1 GiB of addresses. A worker never gives its own
/// back, so this tries first with the heap's. A small machine overcommits only smaller parts.
fn has_room() -> bool {
    let bytes = zeroed::bytes();
    can_hold(1, bytes.saturating_add(GIB)) || can_hold(bytes / GIB + 2, GIB)
}

fn can_hold(parts: usize, bytes: usize) -> bool {
    let mut held = Vec::new();
    for _part in 0..parts {
        let mut part = Vec::<u8>::new();
        if part.try_reserve_exact(bytes).is_err() {
            return false;
        }
        held.push(part);
    }
    true
}
