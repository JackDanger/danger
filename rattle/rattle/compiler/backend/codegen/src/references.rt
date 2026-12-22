// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The verdict looks only for what an item's MIR names, so its recipe must name nothing else.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost {
  from Rattle.codegen.specs.Internal.Names use
    IsHeadOf, IsListed, IsNamedOrUsed, IsUsed, NamesOnly, StartsAtLabel, StartsWith, heads_of
};
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use term_of };
ghost { from Rattle.mir.types use body-Statement as Statement_variants_ };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleTables.Table use IsIn };
ghost { from std.List use map };

use base::ItemId;
use mir::{Body, Entry, List, Statement, Term};
use recipes::{Reference, Use};
use x64_backend::Refusal;

/// `own` is the function whose thunk or descriptor it may name.
#[never_panics]
pub(crate) fn check<'a>(
    references: &[Reference],
    terms: &List<'a, Term<'a>>,
    functions: &[ItemId],
    own: Option<ItemId>,
) -> Result<(), Refusal>
    ensures { IfOk result λ _. NamesOnly (map term_of terms.now) functions.now own references.now }
{
    let types = heads(terms.clone(), false);
    let impls = heads(terms.clone(), true);

    for it in references {
        if !may_name(*it, types.as_slice(), impls.as_slice(), functions, own) {
            return Err(Refusal::Unproved);
        }
    }
    Ok(())
}

/// All but the thunks of the copies that it uses.
#[never_panics]
pub(crate) fn without_copies(references: &[Reference], uses: &[Use]) -> Vec<Reference>
    ensures { Every (IsNamedOrUsed result uses.now) references.now }
{
    let mut named = Vec::with_capacity(references.len());
    for it in references {
        add_unless_used(*it, uses, &mut named);
    }
    named
}

#[never_panics]
fn add_unless_used(it: Reference, uses: &[Use], named: &mut Vec<Reference>)
    ensures keeps { (other : _) → IsIn other named.old → IsIn other named.new }
    ensures adds { IsNamedOrUsed named.new uses.now it }
{
    if !is_used(it, uses) {
        named.push(it);
    }
}

#[never_panics]
fn is_used(reference: Reference, uses: &[Use]) -> bool
    ensures { result ≡ true → IsUsed uses.now reference }
{
    let Reference::Thunk(id) = reference else {
        return false;
    };
    for it in uses {
        if it.copy().to_bits() == id.to_bits() {
            return true;
        }
    }
    false
}

#[never_panics]
fn may_name(
    reference: Reference,
    types: &[ItemId],
    impls: &[ItemId],
    functions: &[ItemId],
    own: Option<ItemId>,
) -> bool
    ensures { result ≡ true → IsListed types.now impls.now functions.now own reference }
{
    match reference {
        Reference::Named(id) => has(types, id),
        Reference::Impl(id) => has(impls, id),
        Reference::Function(id) => has(functions, id),
        Reference::Thunk(id) => is_own(own, id),
        Reference::Descriptor(id) => is_own(own, id),
        Reference::Static(_) => true,
    }
}

#[never_panics]
fn has(all: &[ItemId], id: ItemId) -> bool
    ensures { result ≡ true → IsIn id all.now }
{
    for it in all {
        if it.to_bits() == id.to_bits() {
            return true;
        }
    }
    false
}

#[never_panics]
fn is_own(own: Option<ItemId>, id: ItemId) -> bool
    ensures { result ≡ true → own ≡ Some id }
{
    match own {
        Some(it) => it.to_bits() == id.to_bits(),
        None => false,
    }
}

#[never_panics]
fn heads<'a>(mut terms: List<'a, Term<'a>>, of_impls: bool) -> Vec<ItemId>
    ensures { Every (IsHeadOf (map term_of terms) of_impls) result }
{
    let mut ids = Vec::new();
    while let Some(term) = terms.next() {
        add_head(term, of_impls, &mut ids);
    }
    ids
}

#[never_panics]
fn add_head(term: Term<'_>, of_impls: bool, out: &mut Vec<ItemId>)
    ensures { out.new ≡ out.old ++ heads_of of_impls (term_of term) }
{
    match term {
        Term::Named(id, _) => push_if(!of_impls, id, out),
        Term::Impl(id, _) => push_if(of_impls, id, out),
        _ => {}
    }
}

#[never_panics]
fn push_if(test: bool, id: ItemId, out: &mut Vec<ItemId>)
    ensures { out.new ≡ out.old ++ cond test [ id ] [] }
{
    if test {
        out.push(id);
    }
}

/// MIR drops the part of a coroutine that no label reaches, so there must be none.
#[never_panics]
pub(crate) fn check_entry(start: &Entry<'_>, body: Body<'_>) -> Result<(), Refusal>
    ensures { IfOk result λ _. StartsAtLabel start.now (body_of body) }
{
    match start {
        Entry::Start => Ok(()),
        Entry::Resume(_, _, label_count) => {
            if first_label(body)? >= *label_count {
                return Err(Refusal::IllTyped);
            }
            Ok(())
        }
    }
}

#[never_panics]
fn first_label(mut body: Body<'_>) -> Result<u32, Refusal>
    ensures { IfOk result (StartsWith (body_of body)) }
{
    let Some(first) = body.next() else {
        return Err(Refusal::IllTyped);
    };
    label_of(first)
}

#[never_panics]
fn label_of(statement: Statement<'_>) -> Result<u32, Refusal>
    ensures { IfOk result λ it. statement ≡ Statement_variants_.Label it }
{
    let Statement::Label(number) = statement else {
        return Err(Refusal::IllTyped);
    };
    Ok(number)
}
