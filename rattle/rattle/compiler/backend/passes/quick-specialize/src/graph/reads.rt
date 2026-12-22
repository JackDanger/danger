// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says whose code depends on whose body, for a build that makes some of it again.

ghost { from Rattle.specializer.specs.Internal.Results use IsIndexed };
ghost { from RattleLemmas.Options use IfSome };

use crate::Specializer;
use crate::graph::{self, Graph, RecordId};
use crate::instances::instance_id;
use crate::terms::{Kind, TermId, Terms, mix};
use base::ItemId;

/// A function, an instance or a copy of one, and then what has looked into it.
pub type Use = (ItemId, ItemId);

impl<'a> Specializer<'a> {
    #[never_panics]
    pub(crate) fn add_uses(&self, out: &mut Vec<Use>)
        requires { IsIndexed self.now.b.terms self.now.graph }
    {
        add_all_uses(&self.b.terms, &self.graph, out);
    }
}

#[never_panics]
fn add_all_uses(terms: &Terms<'_>, g: &Graph<'_>, out: &mut Vec<Use>)
    requires { IsIndexed terms.now g.now }
{
    for id in 0..g.records.len() {
        let user = key_of(terms, g, id);
        add_sources(terms, g, id, user, out);
        add_callees(terms, g, id, user, out);
    }
}

/// Its function, the instance that it is a copy of, and that copy's buyer.
#[never_panics]
fn add_sources(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId, user: ItemId, out: &mut Vec<Use>)
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
{
    let (record, function) = (g.records.item(id), graph::item_of(terms, g, id));
    add(function, user, out);
    if record.term != record.instance {
        let hash = graph::instance_of(terms, g, id).hash;
        add(code_id(g, hash), user, out);
        add_buyer(terms, g, record.term, user, out);
    } else if record.is_copied {
        // Another crate's function may be copied with no arguments.
        add(function, instance_id(terms, g, id), out);
    }
    if let Some(owner) = g.owners.item(id) {
        add(owner.id, user, out);
    }
}

/// A private copy's name ends with its buyer, or with that and a class.
#[never_panics]
fn add_buyer(terms: &Terms<'_>, g: &Graph<'_>, name: TermId, user: ItemId, out: &mut Vec<Use>)
    requires { name < length terms.now.nodes }
{
    let Some(purchase) = in_private(terms, name, 1) else {
        return;
    };
    let buyer = match in_private(terms, purchase, 0) {
        Some(buyer) => buyer,
        None => purchase,
    };
    add(code_id(g, terms.known(buyer).hash), user, out);
}

#[never_panics]
fn in_private(terms: &Terms<'_>, name: TermId, index: u32) -> Option<TermId>
    requires { name < length terms.now.nodes }
    ensures { IfSome result λ it. it < length terms.now.nodes }
{
    let node = terms.known(name);
    if matches!(node.kind, Kind::Private) && index < node.arguments.len {
        Some(terms.known_argument(name, index))
    } else {
        None
    }
}

#[never_panics]
fn add_callees(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId, user: ItemId, out: &mut Vec<Use>)
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
{
    let edges = g.plan(id).edges;
    for index in edges.start..g.edges.end_of(edges) {
        let edge = g.edge(index);
        add(key_of(terms, g, edge.callee), user, out);
        if edge.target != edge.callee {
            add(key_of(terms, g, edge.target), user, out);
        }
    }
}

#[never_panics]
fn add(used: ItemId, user: ItemId, out: &mut Vec<Use>) {
    if used != user {
        out.push((used, user));
    }
}

/// A function that isn't generic has its own id, and the rest that of their code.
#[never_panics]
pub(crate) fn key_of(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId) -> ItemId
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
{
    let record = g.records.item(id);
    if record.term == record.instance && graph::instance_of(terms, g, id).arguments.len == 0 {
        return graph::item_of(terms, g, id);
    }
    instance_id(terms, g, id)
}

#[never_panics]
fn code_id(g: &Graph<'_>, hash: u64) -> ItemId {
    ItemId::from_bits(mix(g.crate_id.to_bits(), hash))
}
