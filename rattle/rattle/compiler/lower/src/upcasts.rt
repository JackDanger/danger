// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowers the function that elaboration makes for an upcast.
//!
//! The result has the same address, and a table that is made of parts of the old one.

ghost { from Rattle.lower.specs.Internal.Casting use FailsToChoose, FailsToMake, layout_in };
ghost { from Rattle.lower.specs.Internal.Declaring use CanDeclare };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasing use known_by };
ghost { from Rattle.lower.specs.Items use DefinesUpcast, RefusesUpcast };
ghost { from Rattle.lower.specs.Lowers use OnlyGrows };
ghost { use Rattle.lower.specs.Upcasts as spec };
ghost { from Rattle.lower.types use context-Error as Error };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use written_function_of };
ghost { from Rattle.mir.specs.Meaning use term_of };
ghost { from Rattle.mir.types use ty-Term as Term_variants_ };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use item-ItemKind as ItemKind };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfErr, MatchResult, OnOk };
ghost { from std.List use map };
ghost { from std.Option use map as option_map };

use crate::built_in::BuiltIn;
use crate::checked::to_u32;
use crate::erasure::trait_in;
use crate::{Context, Error, Lowered, Scratch};
use base::ItemId;
use mir::{BodyBuf, List, Local, Operand, Rvalue, Statement, Term, TermBuf, TermIndex};
use types::{Head, Item, ItemKind, LangItem, Signature, Table, Ty};

const POINTER: Local = 0;

const ADDRESS: Local = 1;

const TABLE: Local = 2;

const RESULT: Local = 3;

/// What a `dyn` has at run time.
#[derive(Drop)]
struct Witnesses {
    /// Its bounds that aren't markers, with `Drop` first. A bundle has `Self` and then these.
    bounds: Vec<Ty>,
    /// A `dyn` of one trait other than `Drop` has that trait's table, and no bundle.
    lone_trait: Option<ItemId>,
}

pub(crate) fn upcast(
    cx: &Context<'_>,
    item: &Item,
    signature: &Signature,
    scratch: &mut Scratch,
    out: &mut Lowered,
) -> Result<(), Error>
    requires can { CanDeclare cx.now item.now }
    requires kind { item.now.kind ≡ ItemKind.Function signature.now }
    ensures grows { OnlyGrows out.old out.new }
    ensures defines {
        OnOk result (DefinesUpcast (known_by cx.now) item.now signature.now out.old out.new)
    }
    ensures refuses { IfErr result (RefusesUpcast (known_by cx.now) item.now signature.now) }
{
    let packed = cx.header_in(item, scratch)?.ok_or(Error::InvalidUpcast)?;
    let header = packed.get();
    let (old, new) = witnesses_of(cx, item.table(), signature.ty()).ok_or(Error::InvalidUpcast)?;

    let body = body_for(&header, &old, &new)?;
    let variables = [mir::Ty::NonNull, mir::Ty::NonNull, header.result];
    out.define(
        item.id(),
        &mir::Function {
            generics: mir::Generics {
                parameter_count: header.generics.parameter_count,
                terms: header.generics.terms.clone(),
            },
            parameters: header.parameters.clone(),
            result: header.result,
            variables: List::new(&variables),
            entry: mir::Entry::Start,
            body: body.as_body(),
        },
    );
    Ok(())
}

/// The parameter's, and the result's.
fn witnesses_of(cx: &Context<'_>, table: &Table, signature: Ty) -> Option<(Witnesses, Witnesses)>
    requires { Has table.now signature }
    ensures {
        option_map (λ it. (layout_in it.0, layout_in it.1)) result
        ≡ spec.layouts_of (known_by cx.now) table.now signature
    }
{
    let &[to, from] = table.children_at(signature) else {
        return None;
    };
    Some((behind(cx, table, from)?, behind(cx, table, to)?))
}

fn behind(cx: &Context<'_>, table: &Table, pointer: Ty) -> Option<Witnesses>
    requires { Has table.now pointer }
    ensures { option_map layout_in result ≡ spec.layout_of (known_by cx.now) table.now pointer }
{
    let &object = table.children_at(pointer).first()?;
    if !matches!(table.head_at(object), Head::Dyn) {
        return None;
    }
    let bounds = table_bounds(cx, table, table.children_at(object));
    let lone_trait = lone_in(cx, table, &bounds);
    Some(Witnesses { bounds, lone_trait })
}

fn table_bounds(cx: &Context<'_>, table: &Table, all: &[Ty]) -> Vec<Ty>
    requires { All (Has table.now) all.now }
    ensures value { result ≡ spec.table_bounds (known_by cx.now) table.now all.now }
    ensures has { All (Has table.now) result }
{
    let mut bounds = Vec::new();
    for &bound in all {
        if let Some(trait_id) = trait_in(table, bound)
            && !is_marker(cx, trait_id)
        {
            if is_drop(cx, table, trait_id) {
                bounds.insert(0, bound);
            } else {
                bounds.push(bound);
            }
        }
    }
    bounds
}

fn lone_in(cx: &Context<'_>, table: &Table, bounds: &[Ty]) -> Option<ItemId>
    requires { All (Has table.now) bounds.now }
    ensures { result ≡ spec.lone_in (known_by cx.now) table.now bounds.now }
{
    let &[only] = bounds else {
        return None;
    };
    let trait_id = trait_in(table, only)?;
    if is_drop(cx, table, trait_id) {
        None
    } else {
        Some(trait_id)
    }
}

fn is_drop(cx: &Context<'_>, _table: &Table, trait_id: ItemId) -> bool
    ensures { result ≡ spec.is_drop (known_by cx.now) _table.now trait_id }
{
    matches!(cx.items.lang(LangItem::Drop), Some(id) if id == trait_id)
}

fn is_marker(cx: &Context<'_>, trait_id: ItemId) -> bool
    ensures { result ≡ (known_by cx.now).is_marker trait_id }
{
    if let Some(item) = cx.items.find(trait_id)
        && let ItemKind::Trait(it) = item.kind()
    {
        return it.is_marker();
    }
    false
}

fn body_for(header: &mir::Function<'_>, old: &Witnesses, new: &Witnesses) -> Result<BodyBuf, Error>
    ensures {
        let from = layout_in old.now in
        let to = layout_in new.now in
        let made = spec.body_for (written_function_of header.now) from to in
        MatchResult result
          (λ it. (made ≡ Some (body_of it)) × ¬ spec.HasManyParts from to)
          (FailsToMake made from to)
    }
{
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(ADDRESS, Rvalue::Extract(Operand::Copy(POINTER), 0, 0)));
    body.push(&Statement::Assign(TABLE, Rvalue::Extract(Operand::Copy(POINTER), 0, 1)));

    if !are_same(&old.bounds, &new.bounds) {
        let terms_before = to_u32(header.generics.terms.len()) as usize;
        let whole = to_u32(header.generics.parameter_count as usize + terms_before);
        let (terms, last) = new_terms(old, new, whole)?;
        let mut inside = BodyBuf::new();
        inside.push(&Statement::Assign(TABLE, Rvalue::TablePointer(last)));
        body.push(&Statement::WithWitness(
            Operand::Copy(TABLE),
            trait_of(old)?,
            terms.as_list(),
            List::empty(),
            inside.as_body(),
        ));
    }

    let words = [Operand::Copy(ADDRESS), Operand::Copy(TABLE)];
    body.push(&Statement::Assign(
        RESULT,
        Rvalue::Construct(header.result, 0, List::new(&words)),
    ));
    body.push(&Statement::Return(Operand::Copy(RESULT)));
    Ok(body)
}

fn are_same(these: &[Ty], those: &[Ty]) -> bool
    ensures { result ≡ spec.are_same these.now those.now }
{
    if these.len() != those.len() {
        return false;
    }
    for index in 0..these.len() {
        if these[index].index() != those[index].index() {
            return false;
        }
    }
    true
}

/// A bundle's impl has this id too.
fn trait_of(witnesses: &Witnesses) -> Result<ItemId, Error>
    ensures {
        let it = layout_in witnesses.now in
        MatchResult result
          (λ id. (id ≡ spec.trait_of it) × ¬ spec.IsLargeBundle it)
          (λ error. (error ≡ Error.TooManyParts) × spec.IsLargeBundle it)
    }
{
    match witnesses.lone_trait {
        Some(id) => Ok(id),
        None => BuiltIn::Bundle(witnesses.bounds.len() + 1).checked_id(),
    }
}

fn offered_by(witnesses: &Witnesses) -> &[Ty]
    ensures { result.now ≡ spec.offered_by (layout_in witnesses.now) }
{
    match witnesses.lone_trait {
        Some(_) => &[],
        None => &witnesses.bounds,
    }
}

/// The terms that follow the old witness, which is term `whole`, and the new witness among them.
fn new_terms(old: &Witnesses, new: &Witnesses, whole: TermIndex) -> Result<(TermBuf, u32), Error>
    ensures {
        let made = spec.new_terms whole (layout_in old.now) (layout_in new.now) in
        MatchResult result
          (λ it. (made ≡ Some (map term_of it.0, it.1)) × ¬ spec.IsLargeBundle (layout_in new.now))
          (FailsToChoose made (layout_in new.now))
    }
{
    let parts = parts_for(offered_by(old), &new.bounds).ok_or(Error::InvalidUpcast)?;
    let (first, mut terms) = (to_u32(whole as usize + 1), TermBuf::new());
    if new.lone_trait.is_some() {
        add_parts(whole, &parts, &mut terms);
        return Ok((terms, first));
    }

    let bundle = trait_of(new)?;
    terms.push(&Term::Part(whole, 0));
    add_parts(whole, &parts, &mut terms);
    let count = parts.len() + 1;
    let taken = numbers_from(first, count);
    terms.push(&Term::Impl(bundle, List::new(&taken)));
    Ok((terms, to_u32(first as usize + count)))
}

fn parts_for(old: &[Ty], new: &[Ty]) -> Option<Vec<u32>>
    ensures value { option_map (λ it. it) result ≡ spec.parts_for old.now new.now }
    ensures count { IfSome result λ it. length it ≡ length new.now }
{
    let mut parts = Vec::new();
    for &bound in new {
        parts.push(part_for(old, bound)?);
    }
    Some(parts)
}

fn part_for(bounds: &[Ty], wanted: Ty) -> Option<u32>
    ensures { result ≡ spec.part_from 1 bounds.now wanted }
{
    for index in 0..bounds.len() {
        if bounds[index].index() == wanted.index() {
            return Some(to_u32(index + 1));
        }
    }
    None
}

fn add_parts(whole: TermIndex, parts: &[u32], terms: &mut TermBuf)
    ensures { terms.new ≡ terms.old ++ map (λ part. Term_variants_.Part whole part) parts.now }
{
    for &part in parts {
        terms.push(&Term::Part(whole, part));
    }
}

fn numbers_from(first: TermIndex, count: usize) -> Vec<TermIndex>
    requires { count ≤ 4294967295 }
    ensures { result ≡ spec.numbers_from first count }
{
    let mut numbers = Vec::new();
    for offset in 0..count {
        numbers.push(to_u32(first as usize + offset));
    }
    numbers
}
