// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lifetimes of casts and coercions.

ghost { from Rattle.body.specs.Ranges use CalleeIn };
ghost { from Rattle.body.specs.Typing use IsDynAt, IsStatic, IsWide, ShowEach, tables_in };
ghost { from Rattle.borrowck.specs.Ids.Body use body_of };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasEvidence, HasOrigin };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use IsOwnWitness, Serves, Shows };
ghost { from Rattle.borrowck.specs.Internal.Known.Typed use IsWitnessOf, seen_in };
ghost { from Rattle.known.specs.Calls use SeesCallee };
ghost { from Rattle.known.specs.Scopes use reach };
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from Rattle.types.types use head-Head as Head };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All, Any };

use crate::closures::require_pointer_bounds;
use crate::context::{Context, Scope};
use crate::ids::{EvidenceId, OriginId, key};
use crate::origins::{Holder, static_origin};
use crate::range::IdRange;
use crate::regions::shapes::{implied_origins, subtype_under};
use crate::regions::{Regions, Relations, first_part, nth};
use crate::rules::{Signature, any_value, pointer_signature, signature_of};
use crate::solution::objects::note_object;
use crate::witnesses::range::{close_within, is_above_placeholder, is_below_placeholder};
use base::ItemId;
use body::Callee;
use types::{Head, Table, Ty, trait_in};

/// A cast keeps no lifetime, unless it is between function types.
pub fn cast(
    relations: &mut Relations,
    scope: &Scope<'_>,
    from: Ty,
    regions: Regions,
    to: Ty,
) -> Regions
    requires serves { Serves scope.now relations.old.tables }
    requires from { Has scope.now.table.now from }
    requires to { Has scope.now.table.now to }
    requires ids { regions.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let table = scope.table;
    if !matches!(
        (table.head_at(from), table.head_at(to)),
        (Head::Function { .. }, Head::Function { .. })
    ) {
        return any_value(relations, scope, to);
    }

    let closed = any_value(relations, scope, to);
    let (wanted, placeholders) = relations.open(scope, to, closed, Holder::Placeholder);
    let signature = pointer_signature(relations, scope, from, regions);
    fit(relations, scope, to, signature, wanted, placeholders);
    closed
}

pub fn to_pointer(
    relations: &mut Relations,
    context: &Context<'_>,
    callee: Callee,
    ty: Ty,
) -> Regions
    requires serves { Serves context.now.scope relations.old.tables }
    requires ty { Has context.now.scope.table.now ty }
    requires callee { CalleeIn (body_of context.now) callee }
    requires seen { SeesCallee (reach context.now.scope) callee }
    requires typed {
        (count : ℕ) × IsStatic (seen_in context.now) (body_of context.now) callee count
    }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let closed = any_value(relations, &context.scope, ty);
    let (wanted, placeholders) = relations.open(&context.scope, ty, closed, Holder::Placeholder);
    let signature = signature_of(relations, context, callee, None);
    require_pointer_bounds(relations, context, callee);
    fit(
        relations,
        &context.scope,
        ty,
        signature,
        wanted,
        placeholders,
    );
    closed
}

/// A callee has to fit a pointer's type at every lifetime that the type binds.
fn fit(
    relations: &mut Relations,
    scope: &Scope<'_>,
    ty: Ty,
    signature: Signature,
    wanted: Regions,
    placeholders: IdRange<key::Origin>,
)
    requires serves { Serves scope.now relations.old.tables }
    requires ty { Has scope.now.table.now ty }
    requires signature { signature.end ≤ relations.old.tables.arguments }
    requires wanted { wanted.end ≤ relations.old.tables.regions }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let (mut parts, mut given) = (signature, IdRange::empty());
    while let Some(part) = parts.pop_front() {
        let more = relations.argument_regions(part);
        given = relations.concat(given, more);
    }
    let shape = relations.shape(scope, ty);
    subtype_under(relations, shape, given, wanted, 1);

    let first = relations.tables.next_opened();
    for &bound in relations.tables.all_implied(shape).as_slice() {
        if let (Some(own), Some(theirs)) = (
            implied_origins(relations, shape, bound, given),
            implied_origins(relations, shape, bound, wanted),
        ) {
            require_implied(relations, own, theirs, placeholders);
        }
    }

    let shown = relations.tables.opened_since(first);
    close_within(relations, shown, placeholders);
}

/// Requires a bound that the callee's signature implies, where the pointer's type implies `theirs`.
/// In each pair, the first outlives the second.
fn require_implied(
    relations: &mut Relations,
    own: (OriginId, OriginId),
    theirs: (OriginId, OriginId),
    placeholders: IdRange<key::Origin>,
)
    requires own { HasOrigin relations.old.tables own.0 × HasOrigin relations.old.tables own.1 }
    requires theirs {
        HasOrigin relations.old.tables theirs.0 × HasOrigin relations.old.tables theirs.1
    }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let binds_longer = placeholders.offset_of(theirs.0).is_some();
    let binds_shorter = placeholders.offset_of(theirs.1).is_some();

    // Each call shows `theirs`, unless subtyping can change one of its sides.
    if binds_shorter || (binds_longer && theirs.1 == static_origin()) {
        relations.tables.push_opened(theirs);
    }

    // Any other free origin that flowed into a placeholder would have to be `'static`.
    if binds_shorter
        && !binds_longer
        && is_above_placeholder(relations, own.1, placeholders)
        && !is_below_placeholder(relations, own.0, placeholders)
    {
        relations.flow(own.0, theirs.0);
        relations.flow(theirs.1, own.1);
    } else {
        relations.flow(own.0, own.1);
    }
}

/// A reborrow may shorten a `dyn`'s own lifetime, even behind a `&mut`.
pub fn shorten_dyn(
    relations: &mut Relations,
    context: &Context<'_>,
    pointer: Ty,
    regions: Regions,
) -> Regions
    requires serves { Serves context.now.scope relations.old.tables }
    requires pointer { Has context.now.scope.table.now pointer }
    requires typed { IsWide (seen_in context.now) (body_of context.now) pointer }
    requires ids { regions.end ≤ relations.old.tables.regions }
    requires reference { regions.start < regions.end }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let table = context.scope.table;
    if table.head_at(first_part(table, pointer)) != Head::Dyn {
        return regions;
    }

    let mut rest = regions;
    let (reference, shorter) = (
        rest.split_front(1),
        relations.tables.add_origin(Holder::Statement),
    );
    let longer = relations.cut(&mut rest, 1);
    relations.outlive(longer, shorter);
    let own = relations.single(shorter);
    let both = relations.concat(reference, own);
    relations.concat(both, rest)
}

/// In a `Table<T, dyn ..>`, `T` has to outlive the `dyn` and meet its bounds.
pub fn to_table(
    relations: &mut Relations,
    context: &Context<'_>,
    table_type: Ty,
    witness: Ty,
    markers: &[Ty],
) -> Regions
    requires serves { Serves context.now.scope relations.old.tables }
    requires table_type { Has context.now.scope.table.now table_type }
    requires witness { Has context.now.scope.table.now witness }
    requires markers { All (Has context.now.scope.table.now) markers.now }
    requires typed {
        IsDynAt
          (seen_in context.now)
          (body_of context.now)
          1
          (ShowEach
            (seen_in context.now)
            (body_of context.now)
            (tables_in (seen_in context.now) (body_of context.now) witness ++ markers.now))
          table_type
    }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let (scope, table) = (&context.scope, context.scope.table);
    let (ty, regions) = (
        nth(table.children_at(table_type), 1),
        any_value(relations, scope, table_type),
    );
    let hidden = relations.part_regions(scope, table_type, regions, 0);
    let object = relations.part_regions(scope, table_type, regions, 1);
    let lifetime = relations.origin_at(object, 0);
    relations.outlive(hidden, lifetime);
    note_object(relations, object, lifetime);

    if matches!(table.head_at(witness), Head::DynTable) {
        let tables = &table.children_at(witness)[1..];
        meet_dyn(relations, context, ty, object, hidden, tables, markers);
    } else {
        meet_dyn(relations, context, ty, object, hidden, &[witness], markers);
    }
    regions
}

/// Requires each bound of a `dyn` of the type that it hides.
fn meet_dyn(
    relations: &mut Relations,
    context: &Context<'_>,
    ty: Ty,
    object: Regions,
    hidden: Regions,
    tables: &[Ty],
    markers: &[Ty],
)
    requires serves { Serves context.now.scope relations.old.tables }
    requires ty { Has context.now.scope.table.now ty }
    requires is_dyn { (node_at context.now.scope.table.now ty).head ≡ Head.Dyn }
    requires object { object.end ≤ relations.old.tables.regions }
    requires hidden { hidden.end ≤ relations.old.tables.regions }
    requires tables { All (Has context.now.scope.table.now) tables.now }
    requires markers { All (Has context.now.scope.table.now) markers.now }
    requires typed {
        ShowEach
          (seen_in context.now)
          (body_of context.now)
          (tables.now ++ markers.now)
          (node_at context.now.scope.table.now ty).children
    }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let scope = &context.scope;
    let bounds = scope.table.children_at(ty);
    for index in 0..bounds.len() {
        let closed = relations.part_regions(scope, ty, object, index);
        let (wanted, placeholders) = relations.own_bound(
            scope,
            bounds[index],
            closed,
            Some(hidden),
            Holder::Placeholder,
        );
        let earlier = count_on(scope.table, &bounds[..index], wanted.trait_id);
        let shown = evidence_in_either(relations, scope, tables, markers, wanted.trait_id, earlier);
        relations.meet(scope, shown, wanted, placeholders);
    }
}

fn count_on(table: &Table, bounds: &[Ty], trait_id: ItemId) -> usize {
    bounds
        .iter()
        .filter(|it| trait_in(table, **it) == Some(trait_id))
        .count()
}

/// The witnesses of one trait are in the order of its bounds, of which this many come before.
fn evidence_in_either(
    relations: &mut Relations,
    scope: &Scope<'_>,
    first: &[Ty],
    second: &[Ty],
    trait_id: ItemId,
    earlier: usize,
) -> EvidenceId
    requires serves { Serves scope.now relations.old.tables }
    requires first { All (IsOwnWitness scope.now) first.now }
    requires second { All (IsOwnWitness scope.now) second.now }
    requires some { ∥ Any (IsWitnessOf scope.now trait_id) (first.now ++ second.now) ∥₁ }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasEvidence relations.new.tables result }
    ensures shows { Shows relations.new.tables result (Some trait_id) }
{
    if earlier > 0 {
        if let Some(later) = evidence_after(relations, scope, first, trait_id, earlier) {
            return later;
        }
        if let Some(marker) = evidence_after(relations, scope, second, trait_id, earlier) {
            return marker;
        }
        relations.tables.refuse();
    }
    match evidence_among(relations, scope, first, trait_id) {
        Some(found) => found,
        None => evidence_among(relations, scope, second, trait_id).unwrap(),
    }
}

#[cold]
fn evidence_after(
    relations: &mut Relations,
    scope: &Scope<'_>,
    witnesses: &[Ty],
    trait_id: ItemId,
    earlier: usize,
) -> Option<EvidenceId>
    requires serves { Serves scope.now relations.old.tables }
    requires witnesses { All (IsOwnWitness scope.now) witnesses.now }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IfSome result (HasEvidence relations.new.tables) }
    ensures shows { IfSome result λ it. Shows relations.new.tables it (Some trait_id) }
{
    let witness = witness_after(scope, witnesses, trait_id, earlier)?;
    let own = relations.tables.own();
    Some(relations.evidence_of(scope, scope.home(), witness, own))
}

fn witness_after(
    scope: &Scope<'_>,
    witnesses: &[Ty],
    trait_id: ItemId,
    earlier: usize,
) -> Option<Ty>
    requires { All (IsOwnWitness scope.now) witnesses.now }
    ensures { IfSome result λ it. IsOwnWitness scope.now it × IsWitnessOf scope.now trait_id it }
{
    let mut left = earlier;
    for &witness in witnesses {
        if scope.shows(witness) == Some(trait_id) {
            if left == 0 {
                return Some(witness);
            }
            left -= 1;
        }
    }
    None
}

fn evidence_among(
    relations: &mut Relations,
    scope: &Scope<'_>,
    witnesses: &[Ty],
    trait_id: ItemId,
) -> Option<EvidenceId>
    requires serves { Serves scope.now relations.old.tables }
    requires witnesses { All (IsOwnWitness scope.now) witnesses.now }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IfSome result (HasEvidence relations.new.tables) }
    ensures shows { IfSome result λ it. Shows relations.new.tables it (Some trait_id) }
    ensures none { result ≡ None → All (λ it. ¬ (IsWitnessOf scope.now trait_id it)) witnesses.now }
{
    let own = relations.tables.own();
    for witness in witnesses {
        let shown = relations.evidence_of(scope, scope.home(), *witness, own);
        if relations.tables.evidence(shown).trait_id == trait_id {
            return Some(shown);
        }
    }
    None
}
