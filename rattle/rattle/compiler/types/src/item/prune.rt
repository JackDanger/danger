// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type without its private fields.

ghost { from Rattle.types.specs.Closure.Closed use HasFields };
ghost { from Rattle.types.specs.Fits use FitsGenerics, HasOutlives, HasVariants };
ghost { from Rattle.types.specs.Closure.Mentions use bound_of };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, HasBounds, HasIndexed };
ghost { from Rattle.types.specs.Table use HasAny };

use crate::{
    Definition, Field, Generics, Interner, Item, ItemKind, Outlives, Parameter, Table, Ty, Variant,
};
use base::{Name, checked};

/// Which of a type's fields stay.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kept {
    Nothing,
    Public,
    AllAsHidden,
}

impl Item {
    /// A copy with fewer fields, and without the types that only the others
    /// need, which come last in a table. Any item but a type stays as it is.
    pub fn pruned(&self, fields: Kept) -> Item {
        let (from, ItemKind::Type(definition)) = (self.own_table(), self.kind()) else {
            return self.clone();
        };
        let variants = if fields != Kept::Nothing {
            public_variants(from, definition.variants(), fields == Kept::AllAsHidden)
        } else {
            Vec::new()
        };
        let (table, kept) = prune(from, self.generics(), definition, variants);
        let (path, generics) = (self.path().clone(), self.generics().copy());
        let mut copy = Item::from_parts(
            path,
            self.visibility(),
            self.lang(),
            table,
            generics,
            ItemKind::Type(kept),
        );
        copy.set_stage(self.stage());
        copy
    }
}

fn prune(
    from: &Table,
    generics: &Generics,
    definition: &Definition,
    variants: Vec<Variant>,
) -> (Table, Definition)
    requires generics { FitsGenerics from.now generics.now }
    requires variants { HasVariants from.now variants }
    requires bounds { HasAll from.now definition.now.bounds }
    requires discriminants { HasIndexed from.now definition.now.discriminants }
    ensures generics { FitsGenerics result.0 generics.now }
    ensures variants { HasVariants result.0 result.1.variants }
    ensures bounds { HasAll result.0 result.1.bounds }
    ensures discriminants { HasIndexed result.0 result.1.discriminants }
{
    let mut table = Interner::new(0);
    keep_generics(&mut table, from, generics);
    keep_indexed(&mut table, from, definition.discriminants());
    keep_variants(&mut table, from, &variants);

    // A type's bounds come after its private fields, so they are copied on their own.
    let bounds = copy_all(&mut table, from, definition.bounds());
    (table.finish(), definition.with_types(variants, bounds))
}

fn keep_generics(to: &mut Interner, from: &Table, generics: &Generics)
    requires { FitsGenerics from.now generics.now }
    ensures { FitsGenerics to.new.table generics.now }
{
    keep_parameters(to, from, generics.parameters());
    keep_outlives(to, from, generics.outlives());
    keep_indexed(to, from, generics.defaults());
}

fn keep_parameters(to: &mut Interner, from: &Table, list: &[Parameter])
    requires { HasBounds from.now list.now }
    ensures grows { Grows to.old.table to.new.table }
    ensures has { HasBounds to.new.table list.now }
{
    for index in 0..list.len() {
        keep_parameter(to, from, index, &list[index]);
    }
}

fn keep_outlives(to: &mut Interner, from: &Table, list: &[Outlives])
    requires { HasOutlives from.now list.now }
    ensures grows { Grows to.old.table to.new.table }
    ensures has { HasOutlives to.new.table list.now }
{
    for index in 0..list.len() {
        if let Outlives::Type(ty, _) = list[index] {
            to.copy_through(from, ty);
        }
    }
}

fn keep_indexed(to: &mut Interner, from: &Table, list: &[(u32, Ty)])
    requires { HasIndexed from.now list.now }
    ensures grows { Grows to.old.table to.new.table }
    ensures has { HasIndexed to.new.table list.now }
{
    for index in 0..list.len() {
        to.copy_through(from, list[index].1);
    }
}

fn keep_variants(to: &mut Interner, from: &Table, list: &[Variant])
    requires { HasVariants from.now list.now }
    ensures grows { Grows to.old.table to.new.table }
    ensures has { HasVariants to.new.table list.now }
{
    for index in 0..list.len() {
        keep_fields(to, from, list[index].fields());
    }
}

fn keep_fields(to: &mut Interner, from: &Table, list: &[Field])
    requires { HasFields from.now list.now }
    ensures grows { Grows to.old.table to.new.table }
    ensures has { HasFields to.new.table list.now }
{
    for index in 0..list.len() {
        to.copy_through(from, list[index].ty());
    }
}

/// A table starts with an entry for each parameter.
fn keep_parameter(to: &mut Interner, from: &Table, index: usize, parameter: &Parameter)
    requires { HasAny from.now (bound_of parameter.now) }
    ensures { Grows to.old.table to.new.table × HasAny to.new.table (bound_of parameter.now) }
{
    let own = Ty::from_index(checked::to_u32(index));
    if from.has(own) {
        to.copy_through(from, own);
    }
    if let Parameter::Witness(bound) = parameter {
        to.copy_through(from, *bound);
    }
}

fn copy_all(to: &mut Interner, from: &Table, types: &[Ty]) -> Vec<Ty>
    requires { HasAll from.now types.now }
    ensures { Grows to.old.table to.new.table × HasAll to.new.table result }
{
    let mut copies = Vec::new();
    for &ty in types {
        copies.push(to.copy(from, ty));
    }
    copies
}

fn public_variants(table: &Table, variants: &[Variant], keeps_all: bool) -> Vec<Variant>
    requires { HasVariants table.now variants.now }
    ensures { HasVariants table.now result }
{
    let mut kept = Vec::new();
    for variant in variants {
        kept.push(public_variant(table, variant, keeps_all));
    }
    kept
}

fn public_variant(_table: &Table, variant: &Variant, keeps_all: bool) -> Variant
    requires { HasFields _table.now variant.now.fields }
    ensures { HasFields _table.now result.fields }
{
    let (shown, mut fields) = (variant.shown_count(), Vec::new());
    let mut has_hidden_fields = keeps_all | variant.has_hidden_fields();
    for field in variant.fields() {
        has_hidden_fields |= !field.is_public();
        if keeps_all || fields.len() < shown {
            let position = checked::to_u32(fields.len());
            fields.push(Field::new(
                Name::new(field.name()),
                position,
                field.visibility(),
                field.is_pinned(),
                field.ty(),
            ));
        }
    }

    Variant::new(
        Name::new(variant.name()),
        variant.form(),
        fields,
        has_hidden_fields,
    )
    .with_complete_in(variant.complete_in())
}
