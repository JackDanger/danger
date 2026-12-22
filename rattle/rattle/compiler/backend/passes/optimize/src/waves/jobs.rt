// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the plan has chosen, in the form that the proofs read.

ghost { from Rattle.mir_library.specs.Functions use has_function };
ghost {
  from Rattle.mir_optimizer.specs.Waves.Calls use
    AreClosed, AreFound, AreNew, FindsIds, FindsSources, HaveIds, HaveSources
};
ghost { from Rattle.mir_optimizer.specs.Steps.Resolving use KnowsAmong };
ghost { from Rattle.mir_optimizer.specs.Terms use IsAccepting, count_of };
ghost { from RattleLemmas.Options use IfSome };

use crate::heuristics::{NodeId, Plan};
use crate::passes::resolve::{Statics, statics_in};
use crate::table::at;
use crate::terms::{TermId, Terms};
use base::{ItemId, Name};
use codegen::Named;
use mir::PackedFunction;
use mir_library::{Declarations, Lent};
use std::collections::HashMap;

#[derive(Clone, Copy)]
pub struct Job {
    /// What calls of the result name.
    pub id: ItemId,
    pub instance: TermId,
    pub is_instance: bool,
    /// Its place in `sources` and in `originals`.
    pub source: usize,
}

#[derive(Drop)]
pub struct Jobs<'p, 'l> {
    pub plan: &'p Plan<'l>,
    pub terms: &'p Terms<'l>,
    pub declarations: &'l Declarations,

    pub nodes: &'p HashMap<u64, NodeId>,
    /// One for each node that is chosen.
    pub jobs: Vec<Option<Job>>,
    pub sources: Vec<Named<PackedFunction>>,
    pub originals: Vec<Named<PackedFunction>>,
    pub statics: Statics,
    ghost same_items: { declarations.now.items ≡ terms.now.0 },
    ghost accepting: { IsAccepting terms.now },
    ghost closed: { AreClosed (count_of terms.now) jobs },
    ghost planned: { length jobs ≡ length plan.now.choices },
    ghost named: { FindsIds plan.now.ids nodes.now },
    ghost has_ids: { HaveIds plan.now.ids jobs },
    ghost are_found: { AreFound nodes.now jobs },
    ghost has_sources: { HaveSources terms.now sources jobs },
    ghost are_new: { AreNew sources jobs },
    ghost has_originals: { length originals ≡ length sources },
}

impl<'p, 'l> Jobs<'p, 'l> {
    ghost { from Rattle.mir_optimizer.specs.Waves.Jobs use IsJob, IsNamed };
    ghost { from native.List use get_elem? as slice_get };

    pub fn new(plan: &'p Plan<'l>, originals: Lent<'_>) -> Self
        ensures statics { KnowsAmong result.statics result.declarations.now.list }
        ensures nodes { length result.jobs ≡ length plan.now.choices }
    {
        let mut found = Sources {
            places: HashMap::new(),
            sources: Vec::new(),
            originals: Vec::new(),
        };
        let mut jobs = Vec::new();
        for node in 0..plan.node_count() {
            jobs.push(found.job_for(plan, node, originals));
        }

        let Sources {
            sources,
            originals,
            ..
        } = found;
        let terms = plan.terms();
        let declarations = terms.declarations();
        Jobs {
            plan,
            terms,
            declarations,
            nodes: plan.chosen(),
            jobs,
            sources,
            originals,
            statics: statics_in(declarations.list()),
        }
    }

    /// `None` if the node isn't chosen, or its function has no source.
    pub fn job(&self, node: NodeId) -> Option<Job>
        requires { node < length self.now.jobs }
        ensures { IfSome result (IsJob self.now node) }
    {
        *at(&self.jobs, node as usize)
    }

    pub fn find(&self, id: ItemId) -> Option<(NodeId, Job)>
        ensures { IfSome result λ it. IsNamed self.now id it.0 it.1 }
    {
        let node = *self.nodes.get(&id.to_bits())?;
        let job = self.job(node)?;
        Some((node, job))
    }

    pub fn source(&self, job: Job) -> &Named<PackedFunction>
        requires { (node : _) × IsJob self.now node job }
        ensures { slice_get self.now.sources job.source ≡ Some result.now }
    {
        at(&self.sources, job.source)
    }

    pub fn original(&self, job: Job) -> &Named<PackedFunction>
        requires { (node : _) × IsJob self.now node job }
    {
        at(&self.originals, job.source)
    }

    pub fn name(&self, node: NodeId, job: Job) -> Name
        requires { IsJob self.now node job }
    {
        let name = self.source(job).name();
        if !job.is_instance {
            return name.clone();
        }
        Name::new(&format!("{}#{:016x}", name.as_str(), self.plan.hash(node)))
    }
}

/// The functions that the jobs so far start from.
#[derive(Drop)]
struct Sources {
    places: HashMap<u64, usize>,
    sources: Vec<Named<PackedFunction>>,
    originals: Vec<Named<PackedFunction>>,
    ghost placed: { FindsSources sources places },
}

impl Sources {
    ghost {
      from Rattle.mir_optimizer.specs.Waves.Calls use AreLent, HasSource, HasSourceAt, IsFree
    };
    ghost { from Rattle.mir_optimizer.specs.Waves.Jobs use AddsSources };
    ghost { from Rattle.std_lemmas.specs.Maps use get };
    ghost { from native.Bool use eqb as nat_eq };
    ghost { from native.List use get_elem? as slice_get };

    fn job_for(&mut self, plan: &Plan<'_>, node: NodeId, originals: Lent<'_>) -> Option<Job>
        requires { node < length plan.now.choices }
        ensures id { IfSome result λ job. slice_get plan.now.ids node ≡ Some job.id }
        ensures found { IfSome result λ job. get nat_eq plan.now.chosen job.id ≡ Some node }
        ensures source { IfSome result (HasSource plan.now.graph.terms self.new.sources) }
        ensures adds { AddsSources self.old self.new }
        ensures closed { IfSome result λ job. job.instance < count_of plan.now.graph.terms }
        ensures free { IfSome result λ job. IsFree plan.now.library job.is_instance job.id }
        ensures lent {
            AreLent plan.now.library self.old.sources
            → AreLent plan.now.library self.new.sources
        }
    {
        if !plan.is_chosen(node) {
            return None;
        }
        let chosen = plan.node(node);
        let function = chosen.function;
        let source = match self.places.get(&function.to_bits()) {
            Some(&place) => place,
            None => self.add(function, plan.library(), originals)?,
        };
        self.places.insert(function.to_bits(), source);
        Some(Job {
            id: plan.id(node),
            instance: chosen.instance,
            is_instance: chosen.is_instance,
            source,
        })
    }

    fn add(&mut self, id: ItemId, library: Lent<'_>, originals: Lent<'_>) -> Option<usize>
        ensures source {
            IfSome result λ place. HasSourceAt self.new.sources place λ it. it.id ≡ id
        }
        ensures adds { AddsSources self.old self.new }
        ensures lent {
            AreLent library self.old.sources
            → AreLent library self.new.sources
        }
    {
        let (place, source) = (self.sources.len(), named(id, library)?);
        self.originals.push(named(id, originals)?);
        self.sources.push(source);
        Some(place)
    }
}

fn named(id: ItemId, library: Lent<'_>) -> Option<Named<PackedFunction>>
    ensures id { IfSome result λ it. it.id ≡ id }
    ensures lent { IfSome result λ it. has_function library it.id ≡ true }
{
    let defined = library.function(id)?;
    let source = defined.source.as_ref()?;
    Some(Named::new(id, defined.name.clone(), source.function.clone()))
}
