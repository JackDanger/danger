// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks the jobs, and puts what they made into a `Rewrite`.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.mir_optimizer.specs.Waves.Jobs use HasJobs, IsDone, World };
ghost {
  from Rattle.mir_optimizer.specs.Waves.Results use
    AreChecked, AreIds, DescribesJob, Gathers, LeavesOut, NamesNode
};
ghost { from Rattle.mir_optimizer.specs.Steps.Resolving use KnowsAmong };
ghost { from Rattle.rewrite.specs.Internal.Rewrite use IsRewrite };
ghost { from Rattle.std_lemmas.specs.Maps use contains };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfErr, IfOk };
ghost { from native.Bool use eqb as nat_eq };

use super::jobs::Jobs;
use super::node::Done;
use super::order::arrange;
use crate::finished::Finished;
use crate::heuristics::NodeId;
use crate::table::at;
use crate::terms::{Instance, Mentioned, describe};
use base::ItemId;
use codegen::Named;
use mir::PackedFunction;
use rewrite::Rewrite;
use std::collections::HashSet;

#[derive(Clone, Copy, Debug)]
pub enum Refusal {
    /// This node's instance has no result.
    Node(usize),
}

#[derive(Drop)]
pub struct Results {
    changed: Vec<Named<PackedFunction>>,
    named: Vec<ItemId>,
}

/// It also names an instance that has no result.
pub fn rewrite_from(jobs: Jobs<'_, '_>, done: Vec<Done>) -> Result<Rewrite, Refusal>
    requires statics { KnowsAmong jobs.statics jobs.declarations.now.list }
    requires are_done { (w : World) → HasJobs w jobs → Every (IsDone w jobs) done }
    ensures rewrite { IfOk result IsRewrite }
    ensures refusal { IfErr result (NamesNode jobs) }
{
    let Results { changed, named } = gather(&jobs, done);
    let changed_ids = ids_of(&changed);
    check_jobs(&jobs, &changed_ids)?;
    let exposed = describe_exposed(&jobs);

    let limits = jobs.terms.limits();
    let declarations = jobs.declarations.list().to_vec();
    let Jobs { sources, .. } = jobs;
    let mentioned = leave_out(named, changed_ids);
    Ok(Rewrite::new(limits, sources, mentioned, declarations, changed, exposed))
}

fn describe_exposed(jobs: &Jobs<'_, '_>) -> Vec<Named<PackedFunction>>
    ensures { Every (DescribesJob jobs.now) result }
{
    // It has a slot for each of the plan's terms, so all the instances share one.
    let mut mentioned = Mentioned::new();
    let mut exposed = Vec::new();
    for node in 0..jobs.plan.node_count() {
        add_exposed(jobs, node, &mut mentioned, &mut exposed);
    }
    exposed
}

fn add_exposed(
    jobs: &Jobs<'_, '_>,
    node: NodeId,
    mentioned: &mut Mentioned,
    out: &mut Vec<Named<PackedFunction>>,
)
    requires node { node < length jobs.now.jobs }
    requires earlier { Every (DescribesJob jobs.now) out.old }
    ensures { Every (DescribesJob jobs.now) out.new }
{
    if let Some(it) = description(jobs, node, mentioned) {
        out.push(it);
    }
}

fn description(
    jobs: &Jobs<'_, '_>,
    node: NodeId,
    mentioned: &mut Mentioned,
) -> Option<Named<PackedFunction>>
    requires { node < length jobs.now.jobs }
    ensures { IfSome result (DescribesJob jobs.now) }
{
    let job = jobs.job(node)?;
    if !(job.is_instance & jobs.plan.is_exposed(job.instance)) {
        return None;
    }
    let source = jobs.source(job);
    let instance = Instance {
        function: source.id(),
        term: job.instance,
    };
    let function = describe(jobs.terms, instance, mentioned);
    Some(Named::new(job.id, source.name().clone(), function))
}

fn gather(jobs: &Jobs<'_, '_>, mut done: Vec<Done>) -> Results
    ensures { Gathers done result.changed result.named }
{
    arrange(jobs, &mut done);
    let (mut changed, mut all_named) = (Vec::new(), Vec::new());
    while let Some(it) = done.pop() {
        let Done {
            id,
            name,
            source,
            mut named,
            ..
        } = it;
        let Finished { function, .. } = source;
        changed.push(Named::new(id, name, function));
        all_named.append(&mut named);
    }
    Results {
        changed,
        named: all_named,
    }
}

fn ids_of(items: &[Named<PackedFunction>]) -> HashSet<u64>
    ensures { AreIds items.now (contains nat_eq result) }
{
    let mut ids = HashSet::new();
    for index in 0..items.len() {
        ids.insert(at(items, index).id().to_bits());
    }
    ids
}

/// Each of the others is given once.
fn leave_out(mut ids: Vec<ItemId>, mut known: HashSet<u64>) -> Vec<ItemId>
    ensures { LeavesOut (contains nat_eq known) ids result }
{
    let mut others = Vec::new();
    while let Some(id) = ids.pop() {
        if known.insert(id.to_bits()) {
            others.push(id);
        }
    }
    others
}

fn check_jobs(jobs: &Jobs<'_, '_>, changed: &HashSet<u64>) -> Result<(), Refusal>
    ensures checked { IfOk result λ _. AreChecked jobs.now (contains nat_eq changed.now) }
    ensures refusal { IfErr result (NamesNode jobs.now) }
{
    for node in 0..jobs.jobs.len() {
        if let Some(job) = *at(&jobs.jobs, node)
            && job.is_instance
            && !changed.contains(&job.id.to_bits())
        {
            return Err(Refusal::Node(node));
        }
    }
    Ok(())
}
