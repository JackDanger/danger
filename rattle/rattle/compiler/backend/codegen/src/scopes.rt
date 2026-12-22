// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A proved build's `WithWitness` scopes. `IsClosed` doesn't look inside one, so the verdict does.

ghost { from Rattle.codegen.specs.Internal.Definitions use Adds, HasScope, HasScopes };
ghost {
  from Rattle.codegen.specs.Internal.Scopes use
    AreAmong, IsFirst, ScopesDiffer, head_mentions, is_wanted, mentions_by, mentions_in,
    mentions_of, name_mentions
};
ghost { from Rattle.codegen.specs.Internal.Sides use CoversScopes, IsMet, IsNew, IsPlaced };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Left use tagged_left };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, term_of };
ghost { from Rattle.recipes.types use data-Reference as Reference };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleTables.Table use IsIn, gather };
ghost { from std.List use map };

use crate::BuildError;
use crate::compare::Sides;
use crate::copies::present;
use crate::recipe::define_recipe;
use base::ItemId;
use mir::{Body, Function, FunctionRef, List, Preorder, Rvalue, Statement, Term};
use object::{Declaration, Definition};
use recipes::{Reference, Slots};
use x64_backend::Refusal;

/// `None` stands for a scope itself, so there are at least as many of these as there are scopes.
pub type Mention = Option<Reference>;

// ## Compiling

#[never_panics]
pub(crate) fn define(
    declared: &Declaration,
    id: ItemId,
    function: &Function<'_>,
    slots: &Slots,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    ensures {
        IfOk result λ _.
          Adds out.old out.new
            (HasScopes id function.now slots.now (length slots.now.scopes))
    }
{
    let count = slots.scope_count();
    for index in 0..count {
        define_one(declared, id, function, slots, index, out)?;
    }
    Ok(())
}

#[never_panics]
fn define_one(
    declared: &Declaration,
    id: ItemId,
    function: &Function<'_>,
    slots: &Slots,
    index: usize,
    out: &mut Vec<Definition>,
) -> Result<(), Refusal>
    requires { index < length slots.now.scopes }
    ensures {
        IfOk result λ _. Adds out.old out.new (HasScope id function.now slots.now index)
    }
{
    let scope = slots.scope_id(index)?;
    let recipe = recipes::scope_recipe(&function.generics, slots, index)?;

    let all = mentions(function);
    check_id(id, scope, &all)?;
    check_among(&recipe.references, &all)?;

    define_recipe(declared, scope, recipe, false, out)?;
    Ok(())
}

#[never_panics]
fn check_id(function: ItemId, scope: ItemId, all: &Vec<Mention>) -> Result<(), Refusal>
    ensures { IfOk result λ _. function < scope × scope ≤ function + length all.now }
{
    let (first, own) = (function.to_bits(), scope.to_bits());
    if own <= first || own - first > all.len() as u64 {
        return Err(Refusal::Unproved);
    }
    Ok(())
}

#[never_panics]
fn check_among(named: &Vec<Reference>, all: &Vec<Mention>) -> Result<(), Refusal>
    ensures { IfOk result λ _. AreAmong all.now named.now (length named.now) }
{
    for index in 0..named.len() {
        if !is_among(named[index], all) {
            return Err(Refusal::Unproved);
        }
    }
    Ok(())
}

#[never_panics]
fn is_among(wanted: Reference, all: &Vec<Mention>) -> bool
    ensures { result ≡ true → IsIn (Some wanted) all.now }
{
    for index in 0..all.len() {
        if is_same(all[index], wanted) {
            return true;
        }
    }
    false
}

#[never_panics]
fn is_same(found: Mention, wanted: Reference) -> bool
    ensures { result ≡ true → found ≡ Some wanted }
{
    let Some(it) = found else { return false };
    match (it, wanted) {
        (Reference::Named(a), Reference::Named(b)) => return a.to_bits() == b.to_bits(),
        (Reference::Impl(a), Reference::Impl(b)) => return a.to_bits() == b.to_bits(),
        (Reference::Function(a), Reference::Function(b)) => return a.to_bits() == b.to_bits(),
        _ => return false,
    }
}

#[never_panics]
pub(crate) fn check_distinct(slots: &Slots) -> Result<(), Refusal>
    ensures { IfOk result λ _. ScopesDiffer slots.now (length slots.now.scopes) }
{
    let count = slots.scope_count();
    for index in 0..count {
        let id = slots.scope_id(index)?;
        check_first(slots, index, id)?;
    }
    Ok(())
}

#[never_panics]
fn check_first(slots: &Slots, count: usize, id: ItemId) -> Result<(), Refusal>
    requires { count ≤ length slots.now.scopes }
    ensures { IfOk result λ _. IsFirst slots.now id count }
{
    for index in 0..count {
        let other = slots.scope_id(index)?;
        if other.to_bits() == id.to_bits() {
            return Err(Refusal::Unproved);
        }
    }
    Ok(())
}

// ## The verdict

/// The program has all that the function's scopes name, and no item has an id that one of them may have.
#[never_panics]
pub(crate) fn check(
    sides: &Sides<'_>,
    id: ItemId,
    function: &Function<'_>,
) -> Result<(), BuildError>
    requires { IsPlaced sides.now }
    ensures {
        IfOk result λ _.
          CoversScopes sides.now id (mentions_of function.now) (length (mentions_of function.now))
    }
{
    let all = mentions(function);
    for index in 0..all.len() {
        check_one(sides, id, index, all[index])?;
    }
    Ok(())
}

#[never_panics]
fn check_one(sides: &Sides<'_>, id: ItemId, index: usize, it: Mention) -> Result<(), BuildError>
    requires { IsPlaced sides.now }
    ensures is_new { IfOk result λ _. IsNew sides.now (id + 1 + index) }
    ensures is_met { IfOk result λ _. IsMet sides.now it }
{
    let Some(next) = after(id, index) else {
        return Err(BuildError::SameId(id));
    };
    if !present::is_new(sides, next) {
        return Err(BuildError::SameId(next));
    }

    let Some(named) = it else { return Ok(()) };
    if !is_met(sides, named) {
        return Err(BuildError::Missing(id_of(named)));
    }
    Ok(())
}

#[never_panics]
fn is_met(sides: &Sides<'_>, named: Reference) -> bool
    requires { IsPlaced sides.now }
    ensures { result ≡ true → IsMet sides.now (Some named) }
{
    match named {
        Reference::Function(id) if !sides.has_all_code => present::is_kept(sides, id),
        Reference::Function(id) => present::has_thunk(sides, id),
        _ => present::has(sides, named),
    }
}

#[never_panics]
pub fn after(id: ItemId, index: usize) -> Option<ItemId>
    ensures { IfSome result λ it. it ≡ id + 1 + index }
{
    let bits = id.to_bits();
    if index as u64 >= u64::MAX - bits {
        return None;
    }
    Some(ItemId::from_bits(bits + 1 + index as u64))
}

#[never_panics]
fn id_of(it: Reference) -> ItemId {
    match it {
        Reference::Named(id)
        | Reference::Impl(id)
        | Reference::Function(id)
        | Reference::Thunk(id)
        | Reference::Descriptor(id)
        | Reference::Static(id) => id,
    }
}

// ## What the scopes name

/// The items that the verdict will look for.
#[never_panics]
pub(crate) fn add_ids(function: &Function<'_>, out: &mut Vec<ItemId>) {
    for it in mentions(function) {
        if let Some(named) = it {
            out.push(id_of(named));
        }
    }
}

/// It is empty if the function has none.
#[never_panics]
pub fn mentions(function: &Function<'_>) -> Vec<Mention>
    ensures { result ≡ mentions_of function.now }
{
    let mut all = Vec::new();
    add_body(function.body.clone(), &mut all);
    if all.len() == 0 {
        return all;
    }

    add_heads(function.generics.terms.clone(), &mut all);
    all
}

#[never_panics]
fn add_body(body: Body<'_>, out: &mut Vec<Mention>)
    ensures { out.new ≡ out.old ++ mentions_in false (body_of body) }
{
    let mut walk = Preorder::new(body, false);
    while let Some((statement, is_inside)) = walk.next() {
        add_statement(statement, is_inside, &mut walk, out);
    }
}

/// Leaves the statements inside it to the walk.
#[never_panics]
fn add_statement<'a>(
    statement: Statement<'a>,
    is_inside: bool,
    walk: &mut Preorder<'a, bool>,
    out: &mut Vec<Mention>,
)
    ensures {
        out.new ++ mentions_by (tagged_left walk.new)
        ≡ out.old
          ++ mentions_by ((statement_of statement, is_inside) ∷ tagged_left walk.old)
    }
{
    match statement {
        Statement::Assign(_, Rvalue::FunctionPointer(name)) => add_name(name, is_inside, true, out),
        Statement::Call(_, name, _) => add_name(name, is_inside, false, out),
        Statement::WithWitness(_, _, terms, _, body) => {
            out.push(None);
            add_heads(terms, out);
            walk.enter(&Statement::Block(body), true);
        }
        Statement::WithStorage(..)
        | Statement::Cond(..)
        | Statement::Switch(..)
        | Statement::Block(_)
        | Statement::Loop(_) => walk.enter(&statement, is_inside),
        _ => {}
    }
}

/// A call of a function with no generic arguments needs nothing of it but its code.
#[never_panics]
fn add_name(name: FunctionRef<'_>, is_inside: bool, is_pointer: bool, out: &mut Vec<Mention>)
    ensures {
        out.new ≡ out.old
          ++ name_mentions is_inside is_pointer (function_ref_of name)
    }
{
    if let FunctionRef::Function(id, arguments) = name {
        push_if(is_wanted(is_inside, is_pointer, arguments.len()), id, out);
    }
}

#[never_panics]
fn is_wanted(is_inside: bool, is_pointer: bool, count: usize) -> bool
    ensures { result ≡ is_wanted is_inside is_pointer count }
{
    is_inside & (is_pointer | (count > 0))
}

#[never_panics]
fn push_if(test: bool, id: ItemId, out: &mut Vec<Mention>)
    ensures { out.new ≡ out.old ++ cond test [ Some (Reference.Function id) ] [] }
{
    if test {
        out.push(Some(Reference::Function(id)));
    }
}

#[never_panics]
fn add_heads<'a>(mut terms: List<'a, Term<'a>>, out: &mut Vec<Mention>)
    ensures { out.new ≡ out.old ++ gather head_mentions (map term_of terms) }
{
    while let Some(term) = terms.next() {
        add_head(term, out);
    }
}

#[never_panics]
fn add_head(term: Term<'_>, out: &mut Vec<Mention>)
    ensures { out.new ≡ out.old ++ head_mentions (term_of term) }
{
    match term {
        Term::Named(id, _) => out.push(Some(Reference::Named(id))),
        Term::Impl(id, _) => out.push(Some(Reference::Impl(id))),
        _ => {}
    }
}
