// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a thread has read of finished functions, so that their other callers needn't read them again.

use super::Plan;
use super::endings::makes_calls;
use super::told::{Told, cost_given};
use crate::finished::Finished;
use base::ItemId;
use std::collections::HashMap;

/// How many trials are kept for one function.
const MOST_TRIALS: usize = 8;

/// Each function is known by its id, and has to have one source.
#[derive(Drop)]
pub struct Readings {
    calling: HashMap<u64, bool>,
    trials: HashMap<u64, Vec<Trial>>,
    /// The callees that had no result when they were asked for.
    pub unseen: Vec<u32>,
}

#[derive(Drop)]
struct Trial {
    arguments: Vec<Option<Told>>,
    most: u32,
    runs_often: bool,
    cost: Option<u32>,
}

impl Readings {
    pub fn new() -> Self {
        Readings {
            calling: HashMap::new(),
            trials: HashMap::new(),
            unseen: Vec::new(),
        }
    }

    pub fn makes_calls(&mut self, id: ItemId, source: &Finished, plan: &Plan<'_>) -> bool {
        if let Some(known) = self.calling.get(&id.to_bits()) {
            return *known;
        }
        let found = makes_calls(source.function.get().body.clone(), plan);
        self.calling.insert(id.to_bits(), found);
        found
    }

    pub fn cost_given(
        &mut self,
        id: ItemId,
        source: &Finished,
        arguments: &[Option<Told>],
        most: u32,
        runs_often: bool,
    ) -> Option<u32> {
        let mut trials = self.trials.remove(&id.to_bits()).unwrap_or(Vec::new());
        let cost = match find(&trials, arguments, most, runs_often) {
            Some(trial) => trial.cost,
            None => {
                let body = source.function.get().body.clone();
                let cost = cost_given(body, arguments, most, runs_often);
                trials.truncate(MOST_TRIALS - 1);
                trials.push(Trial {
                    arguments: arguments.to_vec(),
                    most,
                    runs_often,
                    cost,
                });
                cost
            }
        };
        self.trials.insert(id.to_bits(), trials);
        cost
    }
}

fn find<'t>(
    trials: &'t [Trial],
    arguments: &[Option<Told>],
    most: u32,
    runs_often: bool,
) -> Option<&'t Trial> {
    for trial in trials {
        if trial.most == most
            && trial.runs_often == runs_often
            && trial.arguments.as_slice() == arguments
        {
            return Some(trial);
        }
    }
    None
}
