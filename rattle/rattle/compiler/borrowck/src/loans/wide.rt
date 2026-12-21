// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One search that is shared by the loans that flow to many origins.

ghost { from Rattle.borrowck.specs.Ids.Facts use HasLocal, IsLoan };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows };
ghost { from Rattle.borrowck.specs.Ids.Walk use Agree };

use crate::facts::Facts;
use crate::ids::{LocalId, OriginId};
use crate::loans::Loan;
use crate::loans::liveness::{Liveness, StepSet};
use crate::origins::Holder;
use crate::tables::Tables;

#[derive(Drop)]
pub struct Wide {
    /// It has at least each step at which a marked origin is live.
    alive: Option<StepSet>,
    /// By origin. What a marked one flows to is marked too, and the caller holds none.
    marked: Vec<bool>,
    /// By local, whether `alive` has where it is live without counting drops, and counting them.
    added: Vec<(bool, bool)>,
    found: Vec<OriginId>,
}

impl Wide {
    pub fn new() -> Self {
        Wide {
            alive: None,
            marked: Vec::new(),
            added: Vec::new(),
            found: Vec::new(),
        }
    }

    pub fn clear(&mut self) {
        self.alive = None;
    }

    /// A set that has each step at which the loan is alive, unless the caller gets it.
    #[cold]
    pub fn add(
        &mut self,
        facts: &Facts,
        tables: &mut Tables,
        liveness: &mut Liveness,
        loan: Loan,
    ) -> Option<StepSet>
        requires agree { Agree facts.now tables.old }
        requires loan { IsLoan facts.now loan }
        ensures { Grows tables.old tables.new }
    {
        let alive = self.start(facts, tables, liveness);
        tables.start_search(loan.origin);
        while let Some(origin) = tables.next_found() {
            if matches!(self.marked.get(origin.index() as usize), Some(&true)) {
                continue;
            }
            match tables.holder(origin) {
                Holder::Caller => return None,
                Holder::Local {
                    local,
                    is_used_by_drop,
                    ..
                } => self.add_local(facts, liveness, alive, local, is_used_by_drop),
                Holder::Statement | Holder::Placeholder => {}
            }
            self.found.push(origin);
            tables.search_forward();
        }
        self.mark_found();
        Some(alive)
    }

    fn start(&mut self, facts: &Facts, tables: &Tables, liveness: &mut Liveness) -> StepSet {
        self.found.clear();
        if let Some(alive) = self.alive {
            return alive;
        }
        self.marked = vec![false; tables.next_origin().index() as usize];
        self.added = vec![(false, false); facts.next_local().index() as usize];
        let alive = liveness.add_empty(facts.steps());
        self.alive = Some(alive);
        alive
    }

    fn add_local(
        &mut self,
        facts: &Facts,
        liveness: &mut Liveness,
        alive: StepSet,
        local: LocalId,
        is_used_by_drop: bool,
    )
        requires { HasLocal facts.now local }
    {
        if self.is_new(local, is_used_by_drop) {
            let live = liveness.of(facts, local, is_used_by_drop);
            liveness.add_all(alive, live);
        }
    }

    fn is_new(&mut self, local: LocalId, is_used_by_drop: bool) -> bool {
        let Some(added) = self.added.get_mut(local.index() as usize) else {
            return true;
        };
        let (without_drops, with_drops) = *added;
        *added = (
            without_drops || !is_used_by_drop,
            with_drops || is_used_by_drop,
        );
        *added != (without_drops, with_drops)
    }

    fn mark_found(&mut self) {
        while let Some(origin) = self.found.pop() {
            if let Some(mark) = self.marked.get_mut(origin.index() as usize) {
                *mark = true;
            }
        }
    }
}
