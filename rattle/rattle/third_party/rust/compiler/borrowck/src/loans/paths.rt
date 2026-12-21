// Modified by Anthropic, 2026-12-14

//! Where a loan is alive, following each flow only from the step at which it happens.
//!
//! This accepts a borrow that is returned on one path and ends on another.

ghost { from Rattle.borrowck.specs.Ids.Facts use HasStep, IsLoan };
ghost { from Rattle.borrowck.specs.Ids.Rows use StartBelow };
ghost { from Rattle.borrowck.specs.Ids.Tables use HasOrigin, locals_of_holder };
ghost { from Rattle.borrowck.specs.Ids.Walk use Agree };

use crate::facts::Facts;
use crate::ids::{OriginId, StepId, key};
use crate::loans::Loan;
use crate::loans::liveness::{Liveness, StepSet};
use crate::origins::Holder;
use crate::regions::unheld::Unheld;
use crate::tables::Tables;
use crate::tables::table::Table;
use std::collections::HashMap;

/// Stands for the step of a flow that holds at all of them.
const EVERYWHERE: u32 = u32::MAX;

/// A body's flows, each as its source, its step and its target, in that order.
#[derive(Drop)]
pub struct Flows(Vec<(OriginId, u32, OriginId)>);

impl Flows {
    #[cold]
    pub fn new(tables: &Tables) -> Self {
        let mut all = Vec::new();
        for index in 0..tables.next_flow().index() {
            let flow = tables.flow(base::Id::new(index));
            let step = if flow.is_everywhere {
                EVERYWHERE
            } else {
                flow.step.index()
            };
            all.push((flow.from, step, flow.to));
        }
        all.sort_unstable();
        Flows(all)
    }

    fn push_targets(&self, from: OriginId, step: u32, targets: &mut Vec<OriginId>) {
        let start = self.0.partition_point(|it| (it.0, it.1) < (from, step));
        for index in start..self.0.len() {
            let (source, at, target) = self.0[index];
            if source != from || at != step {
                return;
            }
            targets.push(target);
        }
    }
}

/// A search for the pairs of an origin and a step at which it holds the loan.
#[derive(Drop)]
struct Search {
    found: Vec<(OriginId, StepId)>,
    is_found: HashMap<u64, ()>,
    targets: Vec<OriginId>,
    neighbors: Vec<StepId>,
}

/// Where the loan is alive.
#[cold]
pub fn alive_by_path(
    facts: &Facts,
    tables: &Tables,
    flows: &Flows,
    unheld: &Unheld,
    liveness: &mut Liveness,
    loan: Loan,
) -> StepSet
    requires agree { Agree facts.now tables.now }
    requires loan { IsLoan facts.now loan }
{
    let alive = liveness.add_empty(facts.steps());
    let found = follow_paths(facts, tables, flows, liveness, loan);
    for &(origin, step) in found.as_slice() {
        if unheld.keeps_loans(origin) && is_live(facts, liveness, tables.holder(origin), step) {
            liveness.insert(alive, step);
        }
    }
    alive
}

/// Where each origin holds the loan.
#[cold]
pub fn holders_by_path(
    facts: &Facts,
    tables: &Tables,
    liveness: &mut Liveness,
    loan: Loan,
) -> Table<key::Origin, Option<StepSet>>
    requires agree { Agree facts.now tables.now }
    requires loan { IsLoan facts.now loan }
    ensures { length result ≡ tables.now.origins }
{
    let mut holders = Table::new();
    holders.refill(tables.next_origin().index(), None);
    let found = follow_paths(facts, tables, &Flows::new(tables), liveness, loan);
    for &(origin, step) in found.as_slice() {
        let steps = or_empty(facts, liveness, holders.get(origin));
        liveness.insert(steps, step);
        holders.set(origin, Some(steps));
    }
    holders
}

fn or_empty(facts: &Facts, liveness: &mut Liveness, steps: Option<StepSet>) -> StepSet {
    match steps {
        Some(known) => known,
        None => liveness.add_empty(facts.steps()),
    }
}

fn follow_paths(
    facts: &Facts,
    tables: &Tables,
    flows: &Flows,
    liveness: &mut Liveness,
    loan: Loan,
) -> Vec<(OriginId, StepId)>
    requires agree { Agree facts.now tables.now }
    ensures { StartBelow result tables.now.origins }
{
    let mut search = Search {
        found: Vec::new(),
        is_found: HashMap::new(),
        targets: Vec::new(),
        neighbors: Vec::new(),
    };
    search.add(tables, loan.origin, loan.issued);

    let mut next: usize = 0;
    while next < search.found.len() {
        let (origin, step) = search.found[next];
        next += 1;
        // The last step may fall off the end.
        if step.index() < facts.next_step().index() {
            search.follow_flows(tables, flows, origin, step);
            search.follow_control(facts, tables, liveness, origin, step);
        }
    }
    search.found
}

impl Search {
    fn add(&mut self, tables: &Tables, origin: OriginId, step: StepId)
        requires { StartBelow self.old.found tables.now.origins }
        ensures { StartBelow self.new.found tables.now.origins }
    {
        let key = origin.index() as u64 * 0x1_0000_0000 + step.index() as u64;
        if origin.index() < tables.next_origin().index()
            && self.is_found.insert(key, ()).is_none()
        {
            self.found.push((origin, step));
        }
    }

    fn follow_flows(&mut self, tables: &Tables, flows: &Flows, origin: OriginId, step: StepId)
        requires { StartBelow self.old.found tables.now.origins }
        ensures { StartBelow self.new.found tables.now.origins }
    {
        flows.push_targets(origin, step.index(), &mut self.targets);
        flows.push_targets(origin, EVERYWHERE, &mut self.targets);
        while let Some(target) = self.targets.pop() {
            self.add(tables, target, step);
        }
    }

    fn follow_control(
        &mut self,
        facts: &Facts,
        tables: &Tables,
        liveness: &mut Liveness,
        origin: OriginId,
        step: StepId,
    )
        requires found { StartBelow self.old.found tables.now.origins }
        requires agree { Agree facts.now tables.now }
        requires origin { HasOrigin tables.now origin }
        requires step { HasStep facts.now step }
        ensures { StartBelow self.new.found tables.now.origins }
    {
        let holder = tables.holder(origin);
        facts.push_successors(step, &mut self.neighbors);
        while let Some(after) = self.neighbors.pop() {
            if is_live(facts, liveness, holder, after) {
                self.add(tables, origin, after);
            }
        }

        // A lifetime that can't be shortened must have had the loan since its value was made.
        if matches!(
            holder,
            Holder::Local {
                is_covariant: false,
                ..
            }
        ) && is_live(facts, liveness, holder, step)
        {
            facts.push_predecessors(step, &mut self.neighbors);
            while let Some(before) = self.neighbors.pop() {
                self.add(tables, origin, before);
            }
        }
    }
}

fn is_live(facts: &Facts, liveness: &mut Liveness, holder: Holder, step: StepId) -> bool
    requires { locals_of_holder holder ≤ facts.now.locals }
{
    match holder {
        Holder::Caller => true,
        Holder::Local {
            local,
            is_used_by_drop,
            ..
        } => {
            let live = liveness.of(facts, local, is_used_by_drop);
            liveness.contains(live, step)
        }
        Holder::Statement | Holder::Placeholder => false,
    }
}
