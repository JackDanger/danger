// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant that isn't a scalar is a function in MIR, so proofs treat it as one.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

pub(crate) mod cells;
mod expressions;
pub(crate) mod integers;
pub(crate) mod lent;
pub(crate) mod scalars;
pub(crate) mod shapes;
mod static_ids;
pub(crate) mod tables;
pub(crate) mod values;
mod variants;

use crate::headers::unsupported::Unsupported;
use crate::headers::{Headers, closed_items, ill_formed};
use crate::{Contracts, Error};
use antt::{Location, Module, Term};
use base::{ItemId, Name};
use codegen::{Named, Unit};
use goals::Values;
use mir::PackedDeclaration;
use statements::{Stated, Summaries};
use std::collections::{BTreeMap, BTreeSet};
use types::{
    ClosedItems, Head, Implementation, Initializer, Inline, Item, ItemKind, ItemRef, Items,
    KindRef, Owner, Signature, Table, Ty,
};
use values::{Computed, add_reached, held_value, statics_in};

/// What is stated of constants' and statics' values.
#[derive(Drop)]
pub struct Valued {
    /// The items of any crate that have a `NAME-value` here.
    pub items: BTreeSet<ItemId>,
    /// The other crates that those are of.
    pub crates: Vec<Name>,
    /// The statics that a constant's or a public static's value is in, or points to. No author describes them.
    pub read_only: BTreeSet<ItemId>,
    /// Those of them that other crates can reach, and the statics with a cell that they can borrow.
    pub public: Vec<Named<PackedDeclaration>>,
    /// The statics that its traits' and impls' constants are in, or point to.
    pub in_tables: BTreeSet<ItemId>,
}

impl Valued {
    #[never_panics]
    pub fn new() -> Self {
        Valued {
            items: BTreeSet::new(),
            crates: Vec::new(),
            read_only: BTreeSet::new(),
            public: Vec::new(),
            in_tables: BTreeSet::new(),
        }
    }

    #[never_panics]
    fn of(computed: &Computed, values: Values<'_>, own: &BTreeMap<ItemId, Term>) -> Self {
        let (mut valued, mut public) = (Valued::new(), BTreeSet::new());
        for item in own.keys().filter_map(|id| values.items.find(*id)) {
            let Some((held_in, _)) = held_value(item) else {
                continue;
            };
            if item.is_public() {
                add_reached(values.statics, held_in, &mut public);
            }
            if item.is_public() || held_in != item.id() {
                add_reached(values.statics, held_in, &mut valued.read_only);
            }
        }
        for id in held_in_tables(values.items.get()) {
            add_reached(values.statics, id, &mut valued.in_tables);
        }

        // Other crates would take a declared static as read-only, and one with no value may change.
        for id in valued.in_tables.iter() {
            if own.contains_key(id) {
                add_reached(values.statics, *id, &mut public);
            }
        }
        for id in valued.in_tables.iter() {
            if !is_declared_static(values.items, *id) {
                public.insert(*id);
            }
        }
        for (id, mir) in values.statics {
            if goals::can_be_lent(values.items.get(), *id, mir) {
                public.insert(*id);
            }
        }
        valued.public = computed.statics_among(&public);
        valued
    }

    #[never_panics]
    pub fn are_shown_in(&self, contracts: &Contracts) -> bool {
        let shown = Unit::new(Vec::new(), statics_in(contracts.declarations()));
        shown.is_same(&Unit::new(Vec::new(), self.public.clone()))
    }
}

/// Makes each such constant a function, and states those of this crate.
///
/// No description checks a value, so none is stated where a spec could name it. Contracts have only its MIR,
/// and each crate that uses it states it again in private. The link checks that the two agree.
pub fn state(
    headers: &mut Headers,
    computed: &Computed,
    below: &[Contracts],
    stated: &mut Stated,
) -> Result<(), Vec<Error>>
    ensures { headers.new.locations ≡ headers.old.locations }
    panics_only_if { AnttMayPanic }
{
    let mut functions = functions_for(headers.definitions.items())?;
    for item in closed_items(&headers.definitions, &headers.earlier)?.all() {
        if let Some(function) = tables::function_for(item) {
            functions.push(function);
        }
    }
    for function in functions {
        headers.definitions.items_mut().insert(function);
    }

    let (items, statics) = (
        closed_items(&headers.definitions, &headers.earlier)?,
        computed.with_those_of(below),
    );
    let values = Values {
        items,
        summaries: &headers.summaries,
        unstated: &headers.unstated,
        statics: &statics,
    };
    let unsupported = &headers.unsupported;
    let mut own: Vec<ItemId> = headers.locations.keys().copied().collect();
    own.retain(|id| !unsupported.has(*id));
    let mut models = computed.models(values, &own, &stated.described);
    let held = tables::find(values, &own);
    for it in &held {
        if !it.is_proved {
            models.remove(&it.id);
        }
    }
    headers.valued = Valued::of(computed, values, &models);
    let unused = add_foreign(
        values,
        headers.definitions.krate(),
        &computed.mentioned(),
        unsupported,
        &mut models,
    );

    for it in held {
        if let (Some(item), Some(&location)) = (items.find(it.id), headers.locations.get(&it.id))
            && let Err(error) = tables::state(it, item, location, &mut headers.summaries, stated)
        {
            stated.errors.push((item.id(), location, error));
        }
    }

    let mut stating = Stating {
        unconfined: if headers.definitions.is_unconfined() {
            computed.unconfined(items, &headers.summaries)
        } else {
            BTreeSet::new()
        },
        models,
        summaries: &mut headers.summaries,
        unstated: &mut headers.unstated,
        unsupported,
        valued: &mut headers.valued,
    };
    stating.unstated.extend(unused);
    stating.state_all(items, &headers.locations, stated);
    computed.forget_unproved(&headers.valued.items, &mut headers.statics);
    Ok(())
}

/// Adds the model of each value of another crate that this one uses. Returns the constants that it doesn't.
#[never_panics]
fn add_foreign(
    values: Values<'_>,
    krate: &str,
    used: &BTreeSet<ItemId>,
    unsupported: &Unsupported,
    models: &mut BTreeMap<ItemId, Term>,
) -> Vec<ItemId> {
    let mut unused = Vec::new();
    for item in values.items.all() {
        if item.krate() != krate
            && let Some((held_in, _)) = held_value(item)
            && let Some(value) = values.value_in(held_in)
        {
            if (used.contains(&item.id()) || used.contains(&held_in))
                && unsupported.cause_in(item.get().table()).is_none()
                && let Some(model) = values.model(held_in, &value)
            {
                models.insert(item.id(), model);
            } else if held_in != item.id() {
                unused.push(item.id());
            }
        }
    }
    unused
}

#[derive(Drop)]
struct Stating<'a> {
    unconfined: BTreeSet<ItemId>,
    models: BTreeMap<ItemId, Term>,
    summaries: &'a mut Summaries,
    unstated: &'a mut BTreeSet<ItemId>,
    unsupported: &'a Unsupported,
    valued: &'a mut Valued,
}

impl Stating<'_> {
    fn state_all(
        &mut self,
        items: ClosedItems<'_>,
        locations: &BTreeMap<ItemId, Location>,
        stated: &mut Stated,
    )
        panics_only_if { AnttMayPanic }
    {
        for item in items.all() {
            if let Some(&location) = locations.get(&item.id()) {
                // An unsupported constant gets only its summary.
                let outcome = if self.unsupported.has(item.id()) {
                    self.state(item, location.file(), &mut stated.with_nothing())
                } else {
                    self.state(item, location.file(), stated)
                };
                if let Err(error) = outcome {
                    stated.errors.push((item.id(), location, error));
                    self.unstated.insert(item.id());
                }
            } else if self.models.contains_key(&item.id()) {
                self.restate(item, stated);
            }
        }
    }

    /// `Hiding` follows each citation to its new name.
    fn restate(&mut self, item: ItemRef<'_>, stated: &mut Stated)
        panics_only_if { AnttMayPanic }
    {
        let own = std::mem::replace(&mut stated.private_contracts, Module::new());
        let outcome = self.state(item, 0, stated);
        let mut foreign = std::mem::replace(&mut stated.private_contracts, own);
        if outcome.is_err() {
            self.unstated.insert(item.id());
            return;
        }

        for mut definition in foreign.take_definitions() {
            definition.name = restated_name(item.krate(), definition.name.as_str());
            stated.private_contracts.add(definition);
        }
        let krate = Name::new(item.krate());
        if !self.valued.crates.contains(&krate) {
            self.valued.crates.push(krate);
        }
    }

    fn state(
        &mut self,
        item: ItemRef<'_>,
        file: u32,
        stated: &mut Stated,
    ) -> Result<(), statements::Error>
        panics_only_if { AnttMayPanic }
    {
        if let (KindRef::Function(it), Some(_)) = (item.kind(), item.as_trait_constant()) {
            return statements::state_constant(it, true, false, file, self.summaries, stated);
        }
        let (Some((_, ty)), id) = (held_value(item), item.id()) else {
            return Ok(());
        };
        if tables::is_in_static(item) && statements::cite_held(self.summaries, item).is_none() {
            self.unstated.insert(id);
        }
        if let Some(model) = self.models.remove(&id) {
            statements::state_value(ty, model, self.summaries, stated)?;
            self.valued.items.insert(id);
        }

        let (has_value, is_unconfined) = (
            self.valued.items.contains(&id),
            self.unconfined.contains(&id),
        );
        match item.kind() {
            KindRef::Function(it) => statements::state_constant(
                it,
                has_value,
                is_unconfined,
                file,
                self.summaries,
                stated,
            ),
            _ => Ok(()),
        }
    }
}

/// Like `crate-tables-SQUARES-value`.
#[never_panics]
pub(crate) fn restated_name(krate: &str, name: &str) -> Name {
    Name::new(&format!("crate-{krate}-{name}"))
}

/// The statics of its traits' and impls' constants. Another crate may use such an impl, or keep such a default.
#[never_panics]
fn held_in_tables(items: &Items) -> Vec<ItemId> {
    let mut statics = Vec::new();
    for item in items.added() {
        if matches!(item.constant(), Some((owner, _)) if items.is_in_table(owner)) {
            statics.push(lower::value_id(item.id()));
        }
    }
    statics
}

/// As opposed to one that holds a constant or a promoted value.
#[never_panics]
fn is_declared_static(items: ClosedItems<'_>, id: ItemId) -> bool {
    matches!(items.find(id).map(|it| it.kind()), Some(KindRef::Static(_)))
}

#[never_panics]
fn functions_for(items: &Items) -> Result<Vec<Item>, Vec<Error>> {
    let mut functions = Vec::new();
    for item in items.all() {
        if let (ItemKind::Const(result), Some((owner, Initializer::Written))) = (
            item.kind(),
            item.constant(),
        )
            && !items.is_in_table(owner)
        {
            let mut function = as_function(item, owner, *result).ok_or_else(|| ill_formed(
                item.path().as_str(),
            ))?;
            function.set_constant(owner, Initializer::Written);
            functions.push(function);
        }
    }
    Ok(functions)
}

/// A constant that is a method, or that runs at each use, is proved as a function with no clause.
#[never_panics]
pub fn plain_functions(items: &Items) -> Result<Vec<Item>, Vec<Error>> {
    let mut functions = Vec::new();
    for item in items.all() {
        let function = match (item.kind(), item.constant()) {
            (ItemKind::Function(it), Some(_)) => with_signature(
                item,
                item.table().clone(),
                it.clone(),
            ),
            (ItemKind::Const(result), Some((owner, Initializer::AtEachUse))) => as_function(
                item, owner, *result,
            ),
            _ => continue,
        };
        functions.push(function.ok_or_else(|| ill_formed(item.path().as_str()))?);
    }
    Ok(functions)
}

#[never_panics]
fn as_function(constant: &Item, owner: Owner, returned: Ty) -> Option<Item> {
    let mut table = constant.table().clone();
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let ty = table.try_push(head, &[], &[], &[returned])?;
    let signature = Signature::new(
        owner,
        None,
        ty,
        Implementation::Written,
        false,
        Inline::Unmarked,
    );
    with_signature(constant, table, signature)
}

#[never_panics]
fn with_signature(constant: &Item, table: Table, signature: Signature) -> Option<Item> {
    Item::try_new(
        constant.path().clone(),
        constant.visibility(),
        None,
        table,
        constant.generics().clone(),
        ItemKind::Function(signature),
    )
}
