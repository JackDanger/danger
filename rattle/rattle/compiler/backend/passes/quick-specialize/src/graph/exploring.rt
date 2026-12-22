// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds records, decodes their functions and finds what they call.

ghost { from Rattle.specializer.specs.Internal.Codes use Fits };
ghost { from Rattle.specializer.specs.Internal.Core use core_of, term_in };
ghost { from Rattle.specializer.specs.Internal.Graph use Adds, Goes };
ghost { from Rattle.specializer.specs.Internal.Ids use IsExplored };
ghost { from Rattle.specializer.specs.Internal.Links use IsReadyToWalk };
ghost { from Rattle.specializer.specs.Internal.Ready use ServesOpen };
ghost {
  from Rattle.specializer.specs.Internal.Results use
    AddsFunction, AddsRecord, Adjusts, AdjustsWithItems, AreMet, AreSites, AreTermsAt, AreTypes,
    AreValuesOf, Becomes, Explores, GoesIf, HasOrigin, HasPositions, IsFunctionNode, IsIndexed,
    IsInstance, IsInstanceNode, IsItemOf, IsPlainRecord, IsTemplateOf, IsUnread, IsUnusable,
    KeepsMemos, KeepsTemplate
};
ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreBelow };
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use HasTable, IsBefore, StepsIn };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Table use
    AreClosedFunctions, HasRecord, graph_of, within
};
ghost { from Rattle.specializer.specs.Lending use LendsMore };
ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use set };
ghost { from std.Option use some };

use crate::code::Code;
use crate::finish::guards;
use crate::graph::{
    BLANK, Edge, Graph, Origin, Plan, Read, Record, RecordId, Template, UNPLANNED, UNREAD,
    constants,
};
use crate::lender::Lender;
use crate::table::{NONE, Span, Table};
use crate::terms::{Item, Node, TermId, Terms, evaluate, fields, own};
use crate::{Specializer, decode, policy};
use base::{ItemId, Name};
use limits::MAX_SPECIALIZED_NESTING;
use mir::PackedFunction;

/// For a closed function.
#[never_panics]
pub(crate) fn record_of<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    term: TermId,
) -> RecordId
where
    l >= 1,
    logic l
    requires { ServesOpen lender.old (core_of s.old) × IsInstance s.old.b.terms term }
    ensures goes {
        GoesIf lender.new s.old s.new
          (λ _. IsInstance s.old.b.terms term)
          λ _. Adds (core_of s.old) (core_of s.new) × (term_in (core_of s.new) result ≡ some term)
    }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures edges { s.new.graph.edges ≡ s.old.graph.edges }
    ensures is_record { result < length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
{
    let node = s.b.terms.look(term);
    if node.memo != NONE {
        return node.memo;
    }

    let template = template_for(s, lender, node.payload);
    let plan = Plan {
        price: if template.is_copied {
            template.price
        } else {
            0
        },
        is_small: template.is_small,
        has_guard: template.has_guard,
        takes_nothing: template.takes_nothing,
        ..UNPLANNED
    };
    add_function(&mut s.b.terms, &mut s.graph, term, template.is_copied, plan)
}

#[never_panics]
fn add_function<level l>(
    terms: &mut Terms<'_>,
    g: &mut Graph<'_>,
    term: TermId,
    is_copied: bool,
    plan: Plan,
) -> RecordId
where
    l >= 1,
    logic l
    requires {
        (term < length terms.old.nodes) × (plan.edges.start + plan.edges.len ≤ length g.old.edges)
    }
    ensures adds { AddsFunction terms.old terms.new g.old g.new term result }
    ensures more { length g.old.records ≤ length g.new.records }
    ensures is_record { result < length g.new.records }
    ensures edges { g.new.edges ≡ g.old.edges }
{
    let record = Record {
        term,
        instance: term,
        is_copied,
        ..BLANK
    };
    add_record(terms, g, record, plan, None)
}

#[never_panics]
pub(crate) fn add_record<'a, level l>(
    terms: &mut Terms<'_>,
    g: &mut Graph<'a>,
    record: Record,
    plan: Plan,
    owner: Option<Origin<'a>>,
) -> RecordId
where
    l >= 1,
    logic l
    requires {
        («record».term < length terms.old.nodes)
        × (plan.edges.start + plan.edges.len ≤ length g.old.edges)
    }
    ensures adds { AddsRecord terms.old terms.new g.old g.new «record» result }
    ensures more { length g.old.records ≤ length g.new.records }
    ensures is_record { result < length g.new.records }
    ensures edges { g.new.edges ≡ g.old.edges }
{
    let id = g.records.push(record);
    g.plans.all.push(plan);
    g.targets.push(id);
    g.bought.push(NONE);
    g.owners.push(owner);
    g.links.push(NONE);
    terms.set_record(record.term, id);
    id
}

/// The function at its arguments.
#[inline]
#[never_panics]
pub(crate) fn instance_of(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId) -> Node
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
    ensures is { IsInstanceNode terms.now g.now id result }
    ensures indices { IsFunctionNode terms.now g.now result }
{
    terms.look(g.records.item(id).instance)
}

#[never_panics]
pub(crate) fn template_of(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId) -> Template
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
    ensures { IsTemplateOf terms.now g.now id result }
{
    g.templates.item(instance_of(terms, g, id).payload)
}

#[never_panics]
pub(crate) fn item_of(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId) -> ItemId
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
    ensures { IsItemOf terms.now g.now id result }
{
    terms.items.item(instance_of(terms, g, id).payload)
}

#[never_panics]
pub(crate) fn is_leaf(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId) -> bool
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
{
    template_of(terms, g, id).sites.len == 0
}

#[never_panics]
pub(crate) fn is_too_deep(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId) -> bool
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
{
    instance_of(terms, g, id).depth > MAX_SPECIALIZED_NESTING
}

/// Finds what it calls, once.
#[never_panics]
pub(crate) fn explore<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
)
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
    ensures explored { IsExplored s.new.graph.records id }
{
    if !s.graph.records.item(id).is_explored {
        find_calls(s, lender, id);
    }
}

/// An instance with a type that may have no layout stays shared.
#[never_panics]
pub(crate) fn find_calls<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
)
where
    l >= 1,
    logic l
    requires serves { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    requires unusable { IsUnusable s.old.graph.records id }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
    ensures explored { IsExplored s.new.graph.records id }
    ensures ready {
        IsPlainRecord (core_of s.old) id → IsReadyToWalk s.new.b.terms s.new.graph.records id
    }
{
    let record = s.graph.records.item(id);
    let (first_value, first_edge) = (s.graph.evaluated.len(), s.graph.edges.len());
    let has_values = explore_function(s, lender, id);
    let values = s.graph.evaluated.since(first_value);
    let settled = constants::settle(s, lender, id, has_values, values);
    let (edges, plan) = (s.graph.edges.since(first_edge), s.graph.plan(id));
    let explored = Record {
        is_copied: record.is_copied & settled.is_usable,
        is_explored: true,
        is_usable: settled.is_usable,
        values,
        code: settled.code,
        is_fixed: settled.is_fixed,
        ..record
    };
    let plan = Plan {
        edges,
        is_small: plan.is_small & settled.is_usable,
        cost: if settled.is_fixed { 0 } else { plan.cost },
        ..plan
    };
    note_explored(&mut s.graph, id, explored, plan);
}

#[never_panics]
fn note_explored(g: &mut Graph<'_>, id: RecordId, explored: Record, plan: Plan)
    requires {
        (id < length g.old.records) × (plan.edges.start + plan.edges.len ≤ length g.old.edges)
    }
    ensures is { Becomes g.old g.new λ it. record it { records = set it.records id explored } }
    ensures count { length g.new.records ≡ length g.old.records }
    ensures records { g.new.records ≡ set g.old.records id explored }
{
    g.plans.set(id, plan);
    g.records.put(id, explored);
}

#[never_panics]
fn explore_function<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
) -> bool
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes {
        Goes lender.new s.old s.new λ program.
          IsBefore s.old.graph.records s.new.graph.records
          × IsBefore s.old.graph.evaluated s.new.graph.evaluated
          × (IsTrue result → Explores (core_of s.old) (core_of s.new) program.declarations id)
    }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures edges { length s.old.graph.edges ≤ length s.new.graph.edges }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
    ensures plain { IsPlainRecord (core_of s.old) id → IsTrue result }
{
    let (instance, template) = (
        s.graph.records.item(id).instance,
        template_of(&s.b.terms, &s.graph, id),
    );
    if template.code == NONE {
        return false;
    }
    let code = s.graph.codes.item(template.code);
    let node = instance_of(&s.b.terms, &s.graph, id);
    if node.depth > MAX_SPECIALIZED_NESTING || node.arguments.len != template.parameter_count {
        return false;
    }

    let (lists, first) = (&s.b.store.lists, s.graph.evaluated.len());
    if !evaluate_all(
        &mut s.b.terms,
        lists,
        code.terms,
        instance,
        &mut s.graph.evaluated,
    ) {
        return false;
    }
    let values = s.graph.evaluated.since(first);
    if !are_types(
        &s.b.terms,
        lists,
        code.types,
        &s.graph.evaluated,
        values.start,
    ) {
        return false;
    }
    add_edges(s, lender, template.sites, first);
    true
}

/// Says whether each has a value.
#[never_panics]
fn evaluate_all(
    terms: &mut Terms<'_>,
    lists: &Table<u32>,
    open: Span,
    instance: TermId,
    out: &mut Table<TermId>,
) -> bool
    requires inside { Fits «open» lists.now × (instance < length terms.old.nodes) }
    requires terms { AreBelow (within lists.now «open») (length terms.old.nodes) }
    requires table { HasTable terms.old }
    ensures closed {
        AreClosedFunctions (graph_of terms.old) (within lists.now «open»)
        → IsTrue result × (out.new ≡ out.old ++ within lists.now «open»)
    }
    ensures steps {
        StepsIn instance terms.old terms.new λ declarations.
          (values : List ℕ) × (out.new ≡ out.old ++ values)
          × (IsTrue result
              → (length values ≡ «open».len)
                × AreValuesOf declarations terms.old terms.new instance lists.now «open» values)
    }
{
    let environment = evaluate::environment(instance);
    for index in 0..open.len {
        let value = evaluate::value(terms, lists.item(open.at(index)), environment);
        if !fields::is_usable(terms, value) {
            return false;
        }
        out.push(value);
    }
    true
}

#[never_panics]
fn are_types(
    terms: &Terms<'_>,
    lists: &Table<u32>,
    positions: Span,
    values: &Table<TermId>,
    first: u32,
) -> bool
    requires positions { HasPositions lists.now positions values.now first }
    requires terms { AreTermsAt terms.now lists.now positions values.now first }
    ensures types { IsTrue result → AreTypes terms.now lists.now positions values.now first }
    ensures vacuous { positions.len ≡ 0 → IsTrue result }
{
    for index in 0..positions.len {
        let position = lists.item(positions.at(index));
        let value = values.later(first, position);
        if !fields::is_type(terms, value) {
            return false;
        }
    }
    true
}

#[never_panics]
fn add_edges<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    sites: Span,
    first_value: u32,
)
where
    l >= 1,
    logic l
    requires { ServesOpen lender.old (core_of s.old) × AreSites (core_of s.old) sites first_value }
    ensures goes {
        GoesIf lender.new s.old s.new
          (λ _. AreSites (core_of s.old) sites first_value)
          λ _.
            Adds (core_of s.old) (core_of s.new)
            × AreMet (core_of s.new) sites first_value sites.len
    }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures edges { length s.old.graph.edges ≤ length s.new.graph.edges }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
{
    let first_edge = s.graph.edges.len();
    for index in 0..sites.len {
        let (position, loops) = s.decoder.sites.item(sites.at(index));
        let callee = s.graph.evaluated.later(first_value, position);
        add_edge(s, lender, callee, loops, first_edge);
    }
}

#[never_panics]
fn add_edge<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    term: TermId,
    loops: u32,
    first: u32,
)
where
    l >= 1,
    logic l
    requires { ServesOpen lender.old (core_of s.old) × IsInstance s.old.b.terms term }
    ensures goes {
        GoesIf lender.new s.old s.new
          (λ _. IsInstance s.old.b.terms term)
          λ _. Adds (core_of s.old) (core_of s.new) × HasRecord s.new.b.terms term
    }
    ensures more { length s.old.graph.records ≤ length s.new.graph.records }
    ensures edges { length s.old.graph.edges ≤ length s.new.graph.edges }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
{
    let callee = record_of(s, lender, term);
    link(&mut s.graph, callee, loops, first);
}

/// The caller's edges start at `first`, and it has one for each callee.
#[never_panics]
fn link<level l>(g: &mut Graph<'_>, callee: RecordId, loops: u32, first: u32)
where
    l >= 1,
    logic l
    requires { callee < length g.old.records }
    ensures adjusts { Adjusts g.old g.new }
    ensures records { g.new.records ≡ g.old.records }
    ensures edges { length g.old.edges ≤ length g.new.edges }
{
    let link = g.links.item(callee);
    // At the caller's first call of it, the link is another caller's, or none.
    if first <= link && link != NONE {
        let edge = g.edge(link);
        let holds = edge.callee == callee;
        prove! { holds ≡ true };
        let loops = edge.loops.max(loops);
        g.edges.put(link, Edge { loops, ..edge });
        return;
    }
    let link = g.edges.push(Edge {
        callee,
        target: callee,
        loops,
    });
    g.links.put(callee, link);
}

#[never_panics]
pub(crate) fn template_for<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    item: Item,
) -> Template
where
    l >= 1,
    logic l
    requires { (item < length s.old.b.terms.items) × ServesOpen lender.old (core_of s.old) }
    ensures inside { item < length s.new.graph.templates }
    ensures goes {
        Goes lender.new s.old s.new
          λ _. Adds (core_of s.old) (core_of s.new) × KeepsMemos s.old.b.terms s.new.b.terms
    }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
    ensures edges { s.new.graph.edges ≡ s.old.graph.edges }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
{
    let items = s.b.terms.items.len();
    if let Some(template) = claim(&mut s.graph, item, items) {
        return template;
    }
    read_template(s, lender, item, false);
    s.graph.templates.item(item)
}

/// `None` if it hadn't been read, and is to be now.
#[never_panics]
fn claim<level l>(g: &mut Graph<'_>, item: Item, items: u32) -> Option<Template>
where
    l >= 1,
    logic l
    requires { item < items }
    ensures adjusts { AdjustsWithItems g.old g.new items }
    ensures unread { result ≡ None → IsUnread g.new.templates item }
    ensures inside { item < length g.new.templates }
    ensures records { g.new.records ≡ g.old.records }
    ensures edges { g.new.edges ≡ g.old.edges }
{
    g.templates.grow(items, UNREAD);
    let template = g.templates.item(item);
    if template.is_read | (template.code != NONE) {
        return Some(template);
    }
    let is_read = true;
    g.templates.put(
        item,
        Template {
            is_read,
            ..template
        },
    );
    None
}

/// A large function that isn't copied is only decoded when it is to be written.
#[never_panics]
pub(crate) fn read_template<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    item: Item,
    is_written: bool,
) -> Option<()>
where
    l >= 1,
    logic l
    requires inside { (item < length s.old.graph.templates) × (item < length s.old.b.terms.items) }
    requires serves { ServesOpen lender.old (core_of s.old) }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
    ensures edges { s.new.graph.edges ≡ s.old.graph.edges }
    ensures templates { length s.new.graph.templates ≡ length s.old.graph.templates }
    ensures goes {
        GoesIf lender.new s.old s.new
          (λ _. IsUnread s.old.graph.templates item)
          λ _. Adds (core_of s.old) (core_of s.new) × KeepsMemos s.old.b.terms s.new.b.terms
    }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures ledger { s.new.ledger ≡ s.old.ledger }
{
    let id = s.b.terms.items.item(item);
    let defined = lender.function(id)?;
    let (body, plain) = lender.forms(id, defined.body?);
    let (function, reader) = constants::to_decode(body.get(), plain.get());
    let hint = defined.hint;
    let is_own = lender.is_own(id);
    let is_copied = defined.is_generic | defined.header.is_none() & !is_own;
    let is_large = !is_copied
        && function.variables.len() / 2 > s.graph.policy.candidate_size as usize;
    if is_large && !is_written {
        return None;
    }

    let first_item = s.b.terms.items.len();
    own::read(&mut s.b.terms, &function.generics);
    lender.lend_items(&mut s.b.terms, first_item);

    let (first_site, listed) = (s.decoder.sites.len(), s.b.store.listed());
    let others = s.b.store.others.len();
    let first_row = s.b.store.instructions.len();
    let code = decode::decode(&mut s.b, &mut s.decoder, &mut s.marks, &function)?;
    let sized_as = policy::sized_as(&s.b.store, &code, hint);
    let template = Template {
        is_read: true,
        code: NONE,
        sites: s.decoder.sites.since(first_site),
        price: policy::price(
            &code,
            s.b.store
                .listed()
                .saturating_sub(listed)
                .saturating_sub(code.types.len),
        ),
        parameter_count: function.generics.parameter_count,
        hint,
        is_small: !is_large & s.graph.policy.is_small(&code, sized_as, defined.is_generic),
        has_loop: code.has_loop,
        has_others: s.b.store.others.len() != others,
        has_guard: defined.is_generic && guards::has_guard(&s.b.store, &code, first_row),
        takes_nothing: code.parameter_count == 0,
        is_copied,
        is_below: !is_copied & !is_own,
        reader,
    };
    keep_template(&mut s.graph, item, id, defined.name, body, template, code);
    Some(())
}

#[never_panics]
fn keep_template<'a>(
    g: &mut Graph<'a>,
    item: Item,
    id: ItemId,
    name: &'a Name,
    body: &'a PackedFunction,
    template: Template,
    code: Code,
)
    requires { item < length g.old.templates }
    ensures { KeepsTemplate g.old g.new item (id, body.now) template code }
{
    let code = g.codes.push(code);
    g.templates.put(item, Template { code, ..template });
    g.read.push((id, Read::Function(body)));
    g.names.push(name);
}

#[never_panics]
pub(crate) fn name_of<'a, level l>(terms: &Terms<'_>, g: &Graph<'a>, id: RecordId) -> &'a Name
where
    l >= 1,
    logic l
    requires { HasOrigin terms.now g.now id }
{
    g.names.item(template_of(terms, g, id).code)
}

#[never_panics]
pub(crate) fn origin_of<'a, level l>(terms: &Terms<'_>, g: &Graph<'a>, id: RecordId) -> Origin<'a>
where
    l >= 1,
    logic l
    requires { HasOrigin terms.now g.now id }
{
    Origin {
        id: item_of(terms, g, id),
        name: name_of(terms, g, id),
    }
}
