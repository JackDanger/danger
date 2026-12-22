// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `flat`, as the backend for MIR. The optimizing generator may be offered a function first.

use crate::order;
use base::ItemId;
use codegen::ProvedBackend;
use fallback::Cause;
use flat::Backend;
use layout::Layouts;
use mir::Function;
use o3_worker::Worker as Optimizing;
use std::collections::{HashMap, HashSet};
use x64_backend::{Compiled, Signatures};

#[derive(Drop)]
pub(crate) struct Flat {
    backend: Backend,
    /// The functions that it left to the one-pass backend.
    declined: Vec<(ItemId, Cause)>,
    optimizing: Option<Optimizing>,
    offered: HashSet<u64>,
}

impl Flat {
    /// If there are workers, each backend has one, so that no function's code depends on the thread.
    pub(crate) fn for_threads(
        count: usize,
        workers: &mut Vec<Optimizing>,
        offered: &HashSet<u64>,
    ) -> Vec<Flat> {
        let mut all = Vec::new();
        'workers: while let Some(worker) = workers.pop() {
            all.push(Flat::new(Some(worker), offered.clone()));
        }
        if all.is_empty() {
            'threads: for _thread in 0..count {
                all.push(Flat::new(None, HashSet::new()));
            }
        }
        all
    }

    fn new(optimizing: Option<Optimizing>, offered: HashSet<u64>) -> Flat {
        Flat {
            backend: Backend::new(),
            declined: Vec::new(),
            optimizing,
            offered,
        }
    }

    pub(crate) fn put_back(all: &mut Vec<Flat>, workers: &mut Vec<Optimizing>) {
        for it in all {
            if let Some(worker) = it.optimizing.take() {
                workers.push(worker);
            }
        }
    }

    pub(crate) fn declined_by(all: &[Flat]) -> Vec<ItemId> {
        let mut declined = Vec::new();
        'backends: for it in all {
            'functions: for &(id, _) in &it.declined {
                declined.push(id);
            }
        }
        order::sorted(declined)
    }

    pub(crate) fn causes_of(all: &[Flat]) -> HashMap<u64, Cause> {
        let mut causes = HashMap::new();
        'backends: for it in all {
            'functions: for &(id, cause) in &it.declined {
                causes.insert(id.to_bits(), cause);
            }
        }
        causes
    }
}

impl ProvedBackend for Flat {
    fn compile_proved<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        if self.offered.contains(&id.to_bits())
            && let Some(worker) = &mut self.optimizing
            && let Ok(compiled) = worker.compile(id, function, layouts, signatures)
        {
            return Some(compiled);
        }
        let compiled = self.backend.compile(id, function, layouts, signatures);
        if compiled.is_none() {
            self.declined.push((id, self.backend.cause()));
        }
        compiled
    }
}
