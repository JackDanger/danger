// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The witnesses that hold at any lifetimes, as nearly every one of `Drop` does. They relate nothing.

ghost { from Rattle.known.specs.Scopes use reach };
ghost { from Rattle.known.specs.World use IsTrait };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Quantifiers use All };

use crate::context::Scope;
use crate::families::members::trait_of;
use crate::regions::{Regions, Relations};
use base::{ItemId, SmallVec};
use types::{Head, Item, ItemKind, Items, LangItem, Lifetime, Parameter, Table, Ty};
use walk::{Preorder, Seen};

/// Those of the body's witnesses that are known to hold at any lifetimes.
#[derive(Drop)]
pub struct Holding {
    marks: Vec<bool>,
    unconditional: Answers,
    untied: Answers,
}

/// By witness, what a test gave.
#[derive(Drop)]
struct Answers {
    found: Vec<Option<bool>>,
}

impl Answers {
    #[inline]
    fn get(&self, witness: Ty) -> Option<bool> {
        *self.found.get(witness.index() as usize)?
    }

    fn keep(&mut self, witness: Ty, answer: bool) -> bool {
        let index = witness.index() as usize;
        if self.found.len() <= index {
            self.found.resize(index + 1, None);
        }
        self.found[index] = Some(answer);
        answer
    }
}

impl Holding {
    pub fn new() -> Self {
        Holding {
            marks: Vec::new(),
            unconditional: Answers { found: Vec::new() },
            untied: Answers { found: Vec::new() },
        }
    }

    pub fn clear(&mut self) {
        self.marks.clear();
        self.unconditional.found.clear();
        self.untied.found.clear();
    }

    /// Gives the mark that it had.
    #[inline]
    fn mark(&mut self, witness: Ty, holds: bool) -> bool {
        let index = witness.index() as usize;
        if self.marks.len() <= index {
            self.marks.resize(index + 1, false);
        }
        std::mem::replace(&mut self.marks[index], holds)
    }
}

/// Of one of the body's witnesses. Its trait has to have no part but `Self`, so that nothing is ever
/// asked of it.
pub fn is_unconditional(
    found: &mut Holding,
    scope: &Scope<'_>,
    trait_id: ItemId,
    witness: Ty,
) -> bool
    requires known { IsTrait (reach scope.now) trait_id }
    requires has { Has scope.now.table.now witness }
{
    if let Some(answer) = found.unconditional.get(witness) {
        return answer;
    }
    let (item, it) = scope.items.trait_item(trait_id);
    let answer = item.lang() == Some(LangItem::Unconditional)
        || it.parts().len() == 1 && always_holds(found, scope, witness);
    found.unconditional.keep(witness, answer)
}

/// Whether meeting it would only equate a value's one region with new origins.
#[inline]
pub fn ties_nothing(
    relations: &mut Relations,
    scope: &Scope<'_>,
    regions: Regions,
    witness: Ty,
) -> bool
    requires { Has scope.now.table.now witness }
    ensures { relations.new.tables ≡ relations.old.tables }
{
    regions.len() <= 1
        && !relations.tables.is_traced()
        && is_untied(&mut relations.holding, scope, witness)
}

/// Whether reading it gives only new origins and those of type parameters, and asks nothing of them.
fn is_untied(found: &mut Holding, scope: &Scope<'_>, witness: Ty) -> bool
    requires { Has scope.now.table.now witness }
{
    if let Some(answer) = found.untied.get(witness) {
        return answer;
    }
    let answer = always_holds(found, scope, witness) && !has_tie(scope, witness);
    found.untied.keep(witness, answer)
}

fn has_tie(scope: &Scope<'_>, witness: Ty) -> bool
    requires { Has scope.now.table.now witness }
{
    let (mut walk, mut seen) = (Preorder::new(witness), Seen::new());
    while let Some(term) = walk.next() {
        if !seen.is_new(term) {
            continue;
        }
        let is_tied = match scope.head(scope.home(), term) {
            // Its header has to be well formed.
            Head::Impl(id) => gives_family(scope.items.items(), scope.items.item(id)),
            Head::Part(_) | Head::Apply(_) => true,
            head => head.binds_lifetimes(),
        };
        if is_tied || !are_inferred(scope.table.lifetimes_at(term)) {
            return true;
        }
        walk.enter(scope.table.children_at(term));
    }
    false
}

fn always_holds(found: &mut Holding, scope: &Scope<'_>, witness: Ty) -> bool
    requires { Has scope.now.table.now witness }
{
    let (mut walk, mut met) = (Preorder::new(witness), SmallVec::new());
    while let Some(next) = walk.next() {
        if found.mark(next, true) {
            continue;
        }
        met.push(next);
        if !holds_by_terms(scope, next, &mut walk) {
            for &taken_back in met.as_slice() {
                found.mark(taken_back, false);
            }
            return false;
        }
    }
    true
}

/// Whether it always holds if the witnesses among its terms do, which are added to the walk.
fn holds_by_terms(scope: &Scope<'_>, witness: Ty, walk: &mut Preorder<Ty>) -> bool
    requires witness { Has scope.now.table.now witness }
    requires walk { All (Has scope.now.table.now) walk.old }
    ensures { All (Has scope.now.table.now) walk.new }
{
    let terms = scope.table.children_at(witness);
    match scope.head(scope.home(), witness) {
        Head::Parameter(index) => matches!(
            &scope.parameters()[index as usize],
            Parameter::Witness(bound) if is_on_parameter(scope.table, *bound)
        ),
        Head::BuiltIn(_) => {
            walk.enter(&terms[1..]);
            !is_binder(scope.table.head_at(terms[0]))
        }
        Head::Impl(id) => {
            let item = scope.items.item(id);
            let parameters = Scope::of_item(scope.items, item).parameters();
            for index in 0..parameters.len() {
                if let Parameter::Witness(bound) = &parameters[index] {
                    if !is_on_parameter(item.table(), *bound) {
                        return false;
                    }
                    walk.push(terms[index]);
                }
            }
            has_general_header(item)
        }
        _ => false,
    }
}

/// `Self`, if the bound has nothing else.
fn subject(table: &Table, bound: Ty) -> Option<Ty>
    requires { Has table.now bound }
    ensures { HasAny table.now result }
{
    let parts = table.children_at(bound);
    if parts.len() == 1 && table.lifetimes_at(bound).is_empty() {
        Some(parts[0])
    } else {
        None
    }
}

fn is_on_parameter(table: &Table, bound: Ty) -> bool
    requires { Has table.now bound }
{
    matches!(subject(table, bound), Some(ty) if matches!(table.head_at(ty), Head::Parameter(_)))
}

fn is_binder(head: Head) -> bool {
    matches!(head, Head::Function { .. } | Head::Dyn)
}

/// Whether an impl is for every instance of one type, and relates its lifetimes to nothing else. It
/// can then use them only through a value of that type, which is well formed.
pub fn is_self_contained(items: &Items, item: &Item) -> bool
    requires { HasItsTypes item.now }
{
    for parameter in item.generics().parameters() {
        if matches!(parameter, Parameter::Witness(bound) if !is_on_parameter(item.table(), *bound))
        {
            return false;
        }
    }
    has_general_header(item) && !gives_family(items, item)
}

fn gives_family(items: &Items, item: &Item) -> bool {
    if let Some(id) = trait_of(item)
        && let Some(declared) = items.find(id)
        && let ItemKind::Trait(it) = declared.kind()
    {
        return it.has_family();
    }
    true
}

fn has_general_header(item: &Item) -> bool
    requires { HasItsTypes item.now }
{
    if let ItemKind::Impl(it) = item.kind()
        && let Some(header) = it.implements()
        && let Some(ty) = subject(item.table(), header)
    {
        return item.generics().outlives().is_empty() && is_general(item.table(), ty);
    }
    false
}

/// Whether a type names each of its lifetimes and parameters once, and nothing that relates them.
fn is_general(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    let (mut lifetimes, mut parameters) = (SmallVec::new(), SmallVec::new());
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        for &lifetime in table.lifetimes_at(part) {
            if !matches!(lifetime, Lifetime::Declared(index) if is_new(&mut lifetimes, index)) {
                return false;
            }
        }
        let is_free = match table.head_at(part) {
            Head::Parameter(index) => is_new(&mut parameters, index),
            Head::Part(_) => false,
            head => !is_binder(head),
        };
        if !is_free {
            return false;
        }
        walk.enter(table.children_at(part));
    }
    true
}

fn is_new(seen: &mut SmallVec<u32>, index: u32) -> bool {
    let is_new = !seen.as_slice().contains(&index);
    seen.push(index);
    is_new
}

pub fn are_inferred(lifetimes: &[Lifetime]) -> bool {
    lifetimes
        .iter()
        .all(|lifetime| matches!(*lifetime, Lifetime::Inferred))
}
