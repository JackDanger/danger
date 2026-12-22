// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that an impl asks no more of lifetimes than its trait allows.

ghost { from Rattle.borrowck.specs.Faults use FailsIf, KeepsFault, ListsIf };
ghost { from Rattle.borrowck.specs.Ids.Rows use len };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, IsInstance, OnlyAdds };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Impls use
    AreOwnWitnesses, AreParameters, IsHeader, IsImplOf, IsMemberOf
};
ghost { from Rattle.borrowck.specs.Internal.Known.Reading use IsHomeOf };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use
    Fills, FillsHome, IsScopeOf, Sees, Serves, Suits
};
ghost { from Rattle.borrowck.specs.Internal.Known.Witnesses use StartsLike };
ghost { from Rattle.known.specs.Entries use HasImpl };
ghost { from Rattle.known.specs.Scopes use reach, reach_by, seen };
ghost { from Rattle.known.specs.Typed use IsValueOf };
ghost { from Rattle.known.specs.World use IsUsable };
ghost { from Rattle.types.specs.Closure.Closed use HasFields };
ghost { from Rattle.types.specs.Checks.Kinds use Extends, HoldsWitnesses, parameter_count };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use item-ItemKind as ItemKind };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::{Home, Known, Scope, homes};
use crate::families::Clauses;
use crate::families::clauses::check_hidden_impl;
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::shapes::{Implied, Shape, require_well_formed, subtype};
use crate::regions::{Instance, Regions, Relations};
use crate::rules::header_type;
use crate::signature::{
    assume_all, assume_between, assume_well_formed, start_without_bounds, unmet_bounds,
};
use crate::witnesses::bounds::{own_uncached, require_witness_for};
use crate::witnesses::declared::require_declared;
use crate::witnesses::instances::trait_instance;
use crate::witnesses::promises::{assume_promises, require_promises};
use crate::witnesses::{Written, check_part, own_impl_evidence};
use crate::{Error, Scratch};
use base::ItemId;
use known::Marks;
use types::{Field, Head, Impl, Item, ItemKind, Origin, Tested, Ty, parameter_count, trait_in};

impl Scratch {
    /// Gives each error with the impl or the method that has it. The impl must already fit its trait
    /// but for lifetimes.
    pub fn check_impl(&mut self, tested: &mut Tested<'_>, id: ItemId) -> Vec<(ItemId, Error)>
        ensures own { ListsIf self.new.walk.relations.tables result }
        ensures items { tested.new.items.now ≡ tested.old.items.now }
    {
        self.forgive();
        let mut marks = tested.marks();
        let Some(items) = Known::of_impl(tested, &mut marks, id) else {
            return vec![(id, Error::IllFormed)];
        };
        let mut errors = self.errors_in_impl(items, id);
        if let Err(fault) = self.walk.relations.tables.fault() {
            errors.push((id, fault));
        }
        errors
    }

    fn errors_in_impl(&mut self, items: Known<'_>, id: ItemId) -> Vec<(ItemId, Error)>
        requires { HasImpl items id }
        ensures { KeepsFault self.old.walk.relations.tables self.new.walk.relations.tables }
    {
        let (relations, mut errors) = (&mut self.walk.relations, Vec::new());
        let (item, it) = items.impl_item(id);
        let Some(bound) = it.implements() else {
            return errors;
        };
        if let Some(family) = items.family_of_impl(item) {
            check_hidden_impl(relations, items, item, family, &mut errors);
            return errors;
        }

        let of_trait = items.item(trait_in(item.table(), bound).unwrap());
        let header = check_header(relations, items, item, it, bound, of_trait, &mut errors);
        // Any other impl's methods are made from their declarations.
        if it.origin() != Origin::Written {
            return errors;
        }
        for &id in it.members() {
            let member = items.item(id);
            let Some(declared) = items.find(of_trait.id().child(member.name())) else {
                relations.tables.refuse();
                continue;
            };
            if !items.extends(of_trait, declared) {
                relations.tables.refuse();
            } else if !is_general_enough(relations, items, &header, member, declared) {
                errors.push((id, Error::NotGeneralEnough));
            }
        }
        errors
    }
}

/// Whether each of an impl's witnesses is about its `Self`, at the lifetimes that it wrote.
pub fn witnesses_fit_self(tested: &mut Tested<'_>, holder: &Item) -> Result<bool, Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
{
    let mut marks = tested.marks();
    let scope = scope_of_holder(tested, &mut marks, holder).ok_or(Error::IllFormed)?;
    let ItemKind::Impl(it) = holder.kind() else {
        unreachable!()
    };

    let mut relations = Relations::new();
    relations.start(&scope);

    let regions = relations.signature_type(&scope, it.self_ty());
    for &(_, witness) in it.witnesses() {
        require_witness_for(&mut relations, &scope, witness, regions);
    }
    verdict(&mut relations, &scope)
}

/// Whether a type's fields are `Copy` at every lifetime that its impl of `Copy` allows. `extended`
/// is that impl, with a further witness for each field.
pub fn copies_fields(tested: &mut Tested<'_>, extended: &Item) -> Result<bool, Error>
    ensures items { tested.new.items.now ≡ tested.old.items.now }
{
    let mut marks = tested.marks();
    let scope = scope_of_holder(tested, &mut marks, extended).ok_or(Error::IllFormed)?;
    if !scope.items.covers_fields(extended) {
        return Err(Error::IllFormed);
    }
    let ItemKind::Impl(it) = extended.kind() else {
        unreachable!()
    };
    let (ty, witnesses) = (it.self_ty(), it.witnesses());
    let Head::Named(id) = scope.table.head_at(ty) else {
        unreachable!()
    };
    let item = scope.named(ty, id);
    let (ItemKind::Type(definition), ItemKind::Impl(original)) = (
        item.kind(),
        scope.items.find(extended.id()).unwrap().kind(),
    ) else {
        unreachable!()
    };

    let mut relations = Relations::new();
    relations.start(&scope);
    relations.signature_type(&scope, ty);
    let instance = instantiate_named(&mut relations, &scope, item, ty);

    let mut next = original.witnesses().len();
    for variant in definition.variants() {
        let fields = variant.fields();
        require_witnesses_for(
            &mut relations,
            &scope,
            item,
            instance,
            fields,
            witnesses,
            next,
        );
        next += fields.len();
    }
    verdict(&mut relations, &scope)
}

/// Whether all that was asked holds.
fn verdict(relations: &mut Relations, scope: &Scope<'_>) -> Result<bool, Error>
    requires { Serves scope.now relations.old.tables }
    ensures kept { KeepsFault relations.old.tables relations.new.tables }
    ensures refuses { FailsIf relations.new.tables result }
{
    let fits = unmet_bounds(relations, scope).is_empty() && !relations.tables.has_errors();
    relations.tables.fault()?;
    Ok(fits)
}

fn scope_of_holder<'a, 't: 'a>(
    tested: &mut Tested<'t>,
    marks: &'a mut Marks,
    holder: &'a Item,
) -> Option<Scope<'a>>
    ensures own {
        IfSome result λ it. IsScopeOf it holder.now × HoldsWitnesses (seen it) holder.now
    }
    ensures items { tested.new.items.now ≡ tested.old.items.now }
{
    Scope::of_holder(Known::of_table(tested, marks, &[], holder.table())?, holder)
}

#[derive(Drop)]
struct ImplHeader<'a> {
    item: &'a Item,
    bound: Ty,
    of_trait: &'a Item,
    /// That of `bound`, and the bounds between its positions. Only its length outlasts the tables.
    shape: Shape,
    implied: Vec<Implied>,
}

/// The impl has to meet its trait's bounds, those on supertraits and associated types among them.
fn check_header<'a>(
    relations: &mut Relations,
    items: Known<'a>,
    item: &'a Item,
    it: &Impl,
    bound: Ty,
    of_trait: &'a Item,
    errors: &mut Vec<(ItemId, Error)>,
) -> ImplHeader<'a>
    requires header { IsImplOf (reach_by items) item.now bound of_trait.now }
    requires kind { item.now.kind ≡ ItemKind.Impl it.now }
    ensures kept { KeepsFault relations.old.tables relations.new.tables }
    ensures same { (result.item.now ≡ item.now) × (result.of_trait.now ≡ of_trait.now) }
    ensures header { IsHeader (reach_by items) result }
{
    // A returned type may capture more than it holds. `require_promise` meets the real type's witness.
    let keeps_promises = !matches!(it.origin(), Origin::Opaque(_));
    relations.unheld.is_tracked = !keeps_promises;

    let (scope, id) = (Scope::of_item(items, item), item.id());
    relations.start(&scope);

    // Whoever names the type meets its own bounds, also on what it doesn't hold.
    relations.unheld.is_tracked = false;
    header_type(relations, &scope, bound);
    relations.unheld.is_tracked = !keeps_promises;

    let evidence = own_impl_evidence(relations, &scope, id);
    if keeps_promises {
        require_promises(relations, &scope, evidence);
    }
    for &(index, witness) in it.witnesses() {
        check_part(relations, &scope, evidence, index, witness, keeps_promises);
    }

    let shape = relations.shape(&scope, bound);
    push_errors(relations, &scope, id, errors);
    ImplHeader {
        item,
        bound,
        of_trait,
        shape,
        implied: relations.tables.all_implied(shape),
    }
}

pub fn push_errors(
    relations: &mut Relations,
    scope: &Scope<'_>,
    id: ItemId,
    errors: &mut Vec<(ItemId, Error)>,
)
    requires { Serves scope.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let unmet = unmet_bounds(relations, scope);
    for it in unmet.as_slice() {
        let longer = relations.subject(it.longer);
        errors.push((id, Error::MustOutlive { longer }));
    }
    if relations.tables.has_errors() {
        errors.push((id, Error::NotGeneralEnough));
    }
}

/// Whether the method fits its declaration, at whatever lifetimes a caller picks for that.
fn is_general_enough<'a>(
    relations: &mut Relations,
    items: Known<'a>,
    header: &ImplHeader<'_>,
    method: &'a Item,
    declared: &Item,
) -> bool
    requires header { IsHeader (reach_by items) header.now }
    requires method {
        IsMemberOf
          (reach_by items)
          header.now.item.now header.now.of_trait.now method.now declared.now
    }
    ensures { KeepsFault relations.old.tables relations.new.tables }
{
    let scope = Scope::of_item(items, method);
    let from_impl = header.item.generics().lifetimes().len();
    let from_trait = header.of_trait.generics().lifetimes().len();
    let from_caller = declared.generics().lifetimes().len() - from_trait;

    start_without_bounds(relations, &scope, from_impl + from_caller);
    let picked = infer_lifetimes_after(relations, &scope, from_impl);
    assume_header(relations, &scope, header);
    assume_promises(relations, &scope, scope.generics.parameters().len());

    let (Some(ty), Some(declared_ty)) = (method.ty(), declared.ty()) else {
        return false;
    };
    let (shape, own) = (relations.shape(&scope, ty), relations.tables.own());
    let wanted = declared_signature(
        relations,
        &scope,
        header,
        method,
        declared,
        declared_ty,
        picked,
    );
    assume_well_formed(relations, shape, wanted);

    let given = relations.regions_of(&scope, scope.home(), ty, &own);
    subtype(relations, shape, given, wanted);
    require_well_formed(relations, shape, given);
    relations.require_outlives(&scope, method, own);
    unmet_bounds(relations, &scope).is_empty() && !relations.tables.has_errors()
}

/// A struct or an enum, at the arguments that the type writes.
pub fn instantiate_named(
    relations: &mut Relations,
    scope: &Scope<'_>,
    item: &Item,
    ty: Ty,
) -> Instance
    requires serves { Serves scope.now relations.old.tables }
    requires item { IsUsable (reach scope.now) item.now }
    requires ty { Has scope.now.table.now ty × IsValueOf scope.now item.now ty }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsInstance relations.new.tables result }
    ensures suits { Suits result item.now.generics }
    ensures filled { Fills relations.new.tables result item.now (parameter_count item.now) }
{
    let (home, own) = (scope.home(), relations.tables.own());
    let written = Written {
        home,
        within: own,
        lifetimes: homes::lifetimes(home, ty, &own),
        terms: homes::parts(home, ty, &own),
    };
    relations.instantiate(scope, item, Instance::none(), &written)
}

/// The witnesses from `first` on are about the fields, in order.
fn require_witnesses_for(
    relations: &mut Relations,
    scope: &Scope<'_>,
    item: &Item,
    instance: Instance,
    fields: &[Field],
    witnesses: &[(u32, Ty)],
    first: usize,
)
    requires serves { Serves scope.now relations.old.tables }
    requires item { IsUsable (reach scope.now) item.now }
    requires ids { IsInstance relations.old.tables instance }
    requires suits { Suits instance item.now.generics }
    requires filled { Fills relations.old.tables instance item.now (parameter_count item.now) }
    requires fields { HasFields item.now.table fields.now }
    requires witnesses { AreOwnWitnesses scope.now witnesses.now }
    requires enough { first + length fields.now ≤ length witnesses.now }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let home = scope.home_of(item);
    for index in 0..fields.len() {
        let regions = relations.regions_of(scope, home, fields[index].ty(), &instance);
        require_witness_for(relations, scope, witnesses[first + index].1, regions);
    }
}

/// Leaves the method's own lifetimes to be inferred, and gives the caller's that stood there.
fn infer_lifetimes_after(relations: &mut Relations, scope: &Scope<'_>, kept: usize) -> Regions
    requires sees { Sees scope.now relations.old.tables }
    requires arguments {
        length scope.now.generics.now.parameters ≤ relations.old.tables.own_arguments
    }
    requires kept {
        (kept ≤ relations.old.tables.own_lifetimes)
        × (kept < relations.old.tables.origins)
        × (kept ≤ length scope.now.generics.now.lifetimes)
    }
    ensures adds { OnlyAdds relations.old.tables relations.new.tables }
    ensures serves { Serves scope.now relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let (mut picked, mut lifetimes) = (relations.tables.own().lifetimes, IdRange::empty());
    for index in 0..scope.generics.lifetimes().len() {
        let next = if index < kept {
            picked.split_front(1)
        } else {
            let origin = relations.tables.add_origin(Holder::Statement);
            relations.single(origin)
        };
        lifetimes = relations.concat(lifetimes, next);
    }
    let own = relations.tables.own();
    relations.tables.set_own(Instance { lifetimes, ..own });
    picked
}

fn assume_header(relations: &mut Relations, scope: &Scope<'_>, header: &ImplHeader<'_>)
    requires serves { Serves scope.now relations.old.tables }
    requires header { IsHeader (reach scope.now) header.now }
    requires inside {
        StartsLike
          (seen scope.now)
          scope.now.table.now scope.now.generics.now header.now.item.now.path.id
    }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let home = scope.home_of(header.item);
    let instance = own_for(relations, scope, header.item.id(), home);
    assume_all(relations, scope, home, scope.outlives(home), instance);

    let regions = relations.regions_of(scope, home, header.bound, &instance);
    for it in header.implied.as_slice() {
        let fitted = relations.fitted(header.shape, regions);
        assume_between(relations, fitted, it.longer.index(), it.shorter.index());
    }
}

/// The instance at which a member reads its impl's types.
fn own_for(relations: &Relations, scope: &Scope<'_>, outer: ItemId, home: Home<'_>) -> Instance
    requires serves { Serves scope.now relations.now.tables }
    requires home { IsHomeOf (seen scope.now) outer home }
    requires inside { StartsLike (seen scope.now) scope.now.table.now scope.now.generics.now outer }
    ensures valid { IsInstance relations.now.tables result }
    ensures suits { Suits result home.generics.now }
    ensures filled { FillsHome relations.now.tables result home }
{
    own_uncached(relations)
}

/// The trait's signature at this impl, with the method's own type parameters.
fn declared_signature(
    relations: &mut Relations,
    scope: &Scope<'_>,
    header: &ImplHeader<'_>,
    method: &Item,
    declared: &Item,
    declared_ty: Ty,
    picked: Regions,
) -> Regions
    requires serves { Serves scope.now relations.old.tables }
    requires ids { picked.end ≤ relations.old.tables.regions }
    requires header { IsHeader (reach scope.now) header.now }
    requires method {
        IsScopeOf scope.now method.now
        × IsMemberOf
            (reach scope.now)
            header.now.item.now header.now.of_trait.now method.now declared.now
    }
    requires ty { Has declared.now.table declared_ty }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let known = trait_at_impl(relations, scope, header, declared, picked);
    let terms = own_parameters(method);
    let written = Written {
        home: scope.home(),
        within: relations.tables.own(),
        lifetimes: &[],
        terms: &terms,
    };
    let instance = relations.instantiate(scope, declared, known, &written);
    require_declared(relations, scope, method, declared, instance);

    let home = scope.home_of(declared);
    assume_all(relations, scope, home, scope.outlives(home), instance);
    let clauses = relations.families.enter(Clauses::Assumed);
    let regions = relations.regions_of(scope, home, declared_ty, &instance);
    relations.families.clauses = clauses;
    regions
}

/// What a member inherits from the trait, and then the caller's lifetimes.
fn trait_at_impl(
    relations: &mut Relations,
    scope: &Scope<'_>,
    header: &ImplHeader<'_>,
    declared: &Item,
    picked: Regions,
) -> Instance
    requires serves { Serves scope.now relations.old.tables }
    requires ids { picked.end ≤ relations.old.tables.regions }
    requires header { IsHeader (reach scope.now) header.now }
    requires inside {
        StartsLike
          (seen scope.now)
          scope.now.table.now scope.now.generics.now header.now.item.now.path.id
    }
    requires declared { Extends (seen scope.now) header.now.of_trait.now declared.now }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsInstance relations.new.tables result }
    ensures len { len result.arguments ≡ parameter_count header.now.of_trait.now }
    ensures filled { Fills relations.new.tables result declared.now (len result.arguments) }
{
    let evidence = own_impl_evidence(relations, scope, header.item.id());
    let of_trait = trait_instance(relations, scope, evidence);
    Instance::new(
        relations.concat(of_trait.lifetimes, picked),
        of_trait.arguments,
    )
}

/// Those that it doesn't inherit, as types.
fn own_parameters(member: &Item) -> Vec<Ty>
    requires { member.now.generics.inherited ≤ parameter_count member.now }
    ensures {
        AreParameters member.now.generics.inherited (parameter_count member.now) result
    }
{
    let mut types = Vec::new();
    for index in member.generics().inherited()..parameter_count(member) as u32 {
        types.push(Ty::from_index(index));
    }
    types
}
