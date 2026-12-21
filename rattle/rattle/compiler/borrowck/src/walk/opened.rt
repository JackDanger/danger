// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` that a call has opened. Its type, its witnesses and the lifetimes in its bounds are the
//! body's last generics, which no caller chooses.
//!
//! The walk takes them for the caller's. Afterward they become inferred: they get their loans from
//! the `dyn`, and each variable whose type mentions the opened type holds them.

ghost { from Rattle.borrowck.specs.Ids.Body use AreOf, body_of };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasOrigin };
ghost { from Rattle.borrowck.specs.Ids.Walk use GoesOn, IsWalkOf };

use crate::context::{Context, Scope};
use crate::facts::Facts;
use crate::ids::{LocalId, OriginId};
use crate::origins::Holder;
use crate::regions::{Region, Regions, Relations};
use crate::tables::Tables;
use crate::walk::Walk;
use base::Id;
use body::{Callee, Variable};
use types::{Generics, Head, Item, Items, LangItem, Parameter, Table, Ty};

/// How many of a body's generics are its item's.
#[derive(Clone, Copy)]
pub struct Chosen {
    pub lifetimes: usize,
    pub parameters: usize,
    pub has_openings: bool,
}

impl Chosen {
    pub fn new(item: Option<&Item>, of_body: &Generics) -> Self {
        let generics = match item {
            Some(it) if it.generics().parameters().len() < of_body.parameters().len() =>
                it.generics(),
            _ => of_body,
        };
        let parameters = generics.parameters().len();
        Chosen {
            lifetimes: generics.lifetimes().len(),
            parameters,
            has_openings: parameters < of_body.parameters().len(),
        }
    }
}

/// The parameters that one call opens, from its type's up to `end`.
#[derive(Drop)]
pub struct Opening {
    start: u32,
    end: u32,
    /// The origins in the `dyn`'s bounds. Those that are opened lifetimes belong to it too.
    in_bounds: Vec<u32>,
}

impl Walk {
    /// After a call's types have been related.
    #[inline]
    pub fn note_call(&mut self, context: &Context<'_>, callee: Callee)
        requires { IsWalkOf context.now self.old }
        ensures { GoesOn self.old self.new }
    {
        if context.chosen.has_openings && opens(context.scope.items.items(), callee) {
            self.note_opening(context);
        }
    }

    #[cold]
    fn note_opening(&mut self, context: &Context<'_>)
        requires { IsWalkOf context.now self.old }
        ensures { GoesOn self.old self.new }
    {
        if let Some(opening) = open(&mut self.relations, &context.scope) {
            self.openings.push(opening);
        } else {
            self.relations.tables.refuse();
        }
    }

    pub fn infer_openings(&mut self, context: &Context<'_>)
        requires { IsWalkOf context.now self.old }
        ensures { GoesOn self.old self.new }
    {
        self.relations.hidden.clear();
        if !context.chosen.has_openings {
            return;
        }
        self.relations.tables.allow_locals(self.facts.next_local());
        infer(context, &self.facts, &mut self.relations, &self.openings);
        self.openings.clear();
    }
}

fn opens(items: &Items, callee: Callee) -> bool {
    let Callee::Function(id, _) = callee else {
        return false;
    };
    items.lang(LangItem::OpenRef) == Some(id)
        || items.lang(LangItem::OpenMut) == Some(id)
        || items.lang(LangItem::OpenBox) == Some(id)
}

/// The last callee's generic arguments are the opened type and the `dyn`.
fn open(relations: &mut Relations, scope: &Scope<'_>) -> Option<Opening>
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut arguments = relations.tables.last_callee().arguments;
    let (first, second) = (arguments.pop_front()?, arguments.pop_front()?);
    let (mut opened, mut object) = (
        relations.argument_regions(first),
        relations.argument_regions(second),
    );
    let whole = object;
    let (own, lifetime) = (opened.pop_front()?, object.pop_front()?);
    let (Region::Origin(hidden), Region::Origin(bound)) = (
        relations.tables.region(own),
        relations.tables.region(lifetime),
    ) else {
        return None;
    };
    let crate::Subject::Type(start) = relations.subject(hidden) else {
        return None;
    };

    relations.flow(bound, hidden);
    let end = end_of_witnesses(scope.generics.parameters(), start);
    lend_to_witnesses(relations, whole, start, end);
    Some(Opening {
        start,
        end,
        in_bounds: origins_in(&relations.tables, object),
    })
}

fn end_of_witnesses(parameters: &[Parameter], start: u32) -> u32 {
    let mut end = start.saturating_add(1);
    while end < u32::MAX && matches!(parameters.get(end as usize), Some(Parameter::Witness(_))) {
        end += 1;
    }
    end
}

/// An associated type that the `dyn` leaves open may borrow whatever its arguments do.
fn lend_to_witnesses(relations: &mut Relations, object: Regions, start: u32, end: u32)
    requires { object.end ≤ relations.old.tables.regions }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for index in start..end {
        if index > start
            && let Some(witness) = relations.tables.given(index)
        {
            relations.outlive(object, witness.origin);
        }
    }
}

fn origins_in(tables: &Tables, regions: Regions) -> Vec<u32>
    requires { regions.end ≤ tables.now.regions }
{
    let mut found = Vec::new();
    for offset in 0..regions.len() {
        if let Region::Origin(origin) = tables.region(regions.at(offset)) {
            found.push(origin.index());
        }
    }
    found
}

fn infer(context: &Context<'_>, facts: &Facts, relations: &mut Relations, openings: &[Opening])
    requires body { AreOf (body_of context.now) facts.now }
    requires locals { facts.now.locals ≤ relations.old.tables.locals }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let first_flow = relations.tables.next_flow();
    release_lifetimes(&mut relations.tables, context);
    release_parameters(
        relations,
        context.chosen.parameters,
        context.scope.generics.parameters().len(),
    );

    for opening in openings {
        let holders = holders_of(context, facts, opening);
        hold_parameters(facts, relations, opening, &holders);
        hold_lifetimes(context, facts, relations, opening, &holders);
    }
    relations.tables.hold_everywhere(first_flow);
}

fn is_opened_lifetime(context: &Context<'_>, origin: u32) -> bool {
    // The first origin is `'static`.
    origin as usize > context.chosen.lifetimes
        && origin as usize <= context.scope.generics.lifetimes().len()
}

fn release_lifetimes(tables: &mut Tables, context: &Context<'_>)
    ensures { Grows tables.old tables.new }
{
    let named = tables.named_origins();
    for offset in 0..named.len() {
        if is_opened_lifetime(context, offset) {
            tables.release(named.at(offset));
        }
    }
}

/// The parameters come first among the given origins, and a part comes after its whole.
fn release_parameters(relations: &mut Relations, chosen: usize, count: usize)
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut index: u32 = 0;
    while let Some(given) = relations.tables.given(index) {
        if let Some((whole, _, _)) = given.part_of {
            release_part(relations, whole.index(), given.origin);
        } else if chosen <= index as usize && (index as usize) < count {
            relations.tables.release(given.origin);
        }
        index += 1;
    }
}

fn release_part(relations: &mut Relations, whole: u32, part: OriginId)
    requires { HasOrigin relations.old.tables part }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if whole < relations.tables.next_origin().index()
        && !matches!(relations.tables.holder(Id::new(whole)), Holder::Caller)
    {
        relations.tables.release(part);
        relations.flow(Id::new(whole), part);
    }
}

/// The locals whose types mention one of its parameters.
fn holders_of(context: &Context<'_>, facts: &Facts, opening: &Opening) -> Vec<u32>
    requires { AreOf (body_of context.now) facts.now }
{
    let (marked, mut holders) = (mentions(context.table(), opening), Vec::new());
    for index in 0..facts.variable_count() {
        let variable = Variable::from_index(index);
        if is_marked(&marked, context.function.declaration(variable).ty)
            && let Some(local) = facts.local_of(variable)
        {
            holders.push(local.index());
        }
    }
    holders
}

/// For each entry. Its parts come before it.
fn mentions(table: &Table, opening: &Opening) -> Vec<bool> {
    let mut marked = Vec::new();
    for index in 0..table.len() {
        let is_mentioned = has_parameter(table, opening, &marked, Ty::from_index(index));
        marked.push(is_mentioned);
    }
    marked
}

fn has_parameter(table: &Table, opening: &Opening, marked: &[bool], ty: Ty) -> bool {
    if !table.has(ty) {
        return false;
    }
    for &part in table.children_at(ty) {
        if is_marked(marked, part) {
            return true;
        }
    }
    matches!(table.head_at(ty), Head::Parameter(index) if opening.start <= index && index < opening.end)
}

fn is_marked(marked: &[bool], ty: Ty) -> bool {
    matches!(marked.get(ty.index() as usize), Some(&true))
}

fn hold_parameters(facts: &Facts, relations: &mut Relations, opening: &Opening, holders: &[u32])
    requires { facts.now.locals ≤ relations.old.tables.locals }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for index in opening.start..opening.end {
        if let Some(given) = relations.tables.given(index) {
            hold(facts, relations, holders, given.origin, true);
        }
    }
}

fn hold_lifetimes(
    context: &Context<'_>,
    facts: &Facts,
    relations: &mut Relations,
    opening: &Opening,
    holders: &[u32],
)
    requires { facts.now.locals ≤ relations.old.tables.locals }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let named = relations.tables.named_origins();
    for offset in 0..named.len() {
        if is_opened_lifetime(context, offset) && opening.in_bounds.contains(&offset) {
            let lifetime = named.at(offset);
            hold(facts, relations, holders, lifetime, false);
            share_loans(relations, opening, lifetime);
        }
    }
}

/// The opened type may borrow for a lifetime in its bounds. If it does, that lifetime is already
/// known to outlive the `dyn`'s, so only loans pass this way.
fn share_loans(relations: &mut Relations, opening: &Opening, lifetime: OriginId)
    requires { HasOrigin relations.old.tables lifetime }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let between = relations.tables.add_origin(Holder::Statement);
    relations.assumptions.pass_only_loans(between);
    relations.flow(lifetime, between);
    for index in opening.start..opening.end {
        if let Some(given) = relations.tables.given(index) {
            relations.flow(between, given.origin);
        }
    }
}

fn hold(
    facts: &Facts,
    relations: &mut Relations,
    holders: &[u32],
    origin: OriginId,
    is_covariant: bool,
)
    requires locals { facts.now.locals ≤ relations.old.tables.locals }
    requires origin { HasOrigin relations.old.tables origin }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for &index in holders {
        if index < facts.next_local().index() {
            hold_in(relations, Id::new(index), origin, is_covariant);
        }
    }
}

fn hold_in(relations: &mut Relations, local: LocalId, origin: OriginId, is_covariant: bool)
    requires local { local < relations.old.tables.locals }
    requires origin { HasOrigin relations.old.tables origin }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let copy = relations.tables.add_origin(Holder::Local {
        local,
        is_covariant,
        is_used_by_drop: true,
    });
    relations.flow(origin, copy);
    relations.flow(copy, origin);
    relations.hidden.push(copy.index());
}
