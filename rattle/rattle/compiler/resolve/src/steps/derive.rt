// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The impls that nobody writes.

ghost { from Rattle.resolve.specs.Arities use HaveSubjects };
ghost { from Rattle.resolve.specs.Presence use Gains };
ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, items_of };
ghost {
  from Rattle.resolve.specs.Terms use
    HasFirsts, HasTrait, HaveTheirTraits, IsBound, IsOneOf, function_kind
};
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from Rattle.types.specs.Checks.Kinds use parameter_count };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, count };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::definitions::Home;
use crate::inferred::{Condition, Rule};
use crate::scope::{Elision, Fact, Scope, has_same};
use crate::terms::{Arguments, TraitBound, add_item, add_items, intern, intern_bound};
use crate::{Definitions, Error};
use base::{ItemId, checked};
use expansion::Projection;
use types::proved::Inference;
use types::{
    FullName, Head, Impl, Implementation, Inline, Item, ItemKind, Items, LangItem, Origin, Owner,
    Parameter, Signature, Table, Ty, Visibility,
};
use walk::Preorder;

/// An impl for every instance of a type that meets the conditions, and then its methods.
pub(crate) fn derive<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    module: ItemId,
    item: &'a Item,
    trait_id: ItemId,
    conditions: &[(Ty, ItemId)],
    origin: Origin,
    is_copy: bool,
) -> Result<Vec<Item>, Error>
    requires subjects { HaveSubjects item.now conditions.now }
    requires traits { HasTraits definitions.now.items }
    requires names { HasItsTraits definitions.now.items item.now }
    ensures { IfOk result (λ it. HaveTheirTraits definitions.now.items it) }
{
    let mut scope = Scope::new(definitions, module);
    scope.adopt(types, item);

    let asked_for = asked_for(definitions.items(), trait_id, origin);
    let self_ty = conditional_type(&mut scope, types, item, asked_for, conditions)?;
    if asked_for.is_some() {
        assume_implicit(&mut scope, types, item.id())?;
    }

    let bound = scope.plain_bound(types, self_ty, trait_id)?;
    unwritten_impl(&scope, types, item.path(), bound, origin, is_copy)
}

/// The same, for the instances where each type parameter and each of these projections has the trait.
pub(crate) fn derive_by_parameters<'a>(
    mut scope: Scope<'a>,
    types: &mut Inference,
    item: &'a Item,
    trait_id: ItemId,
    projections: &[Projection<'a>],
    is_copy: bool,
) -> Result<Vec<Item>, Error>
    requires given { IsReady scope types.old }
    requires names { HasItsTraits (items_of scope) item.now }
    ensures { IfOk result (λ it. HaveTheirTraits (items_of scope) it) }
{
    scope.adopt(types, item);
    scope.enter_type(types, item.id());
    let mut subjects = type_parameters(types, item);
    push_projections(&mut scope, types, projections, &mut subjects)?;

    let asked_for = asked_for(scope.items(), trait_id, Origin::Derived);
    let self_ty = conditional_type(&mut scope, types, item, asked_for, &[])?;
    for index in 0..subjects.len() {
        let condition = scope.plain_bound(types, subjects[index], trait_id)?;
        scope.assume(types, condition);
    }
    // No value of a type under a `for<..>` is held, so none is dropped.
    if scope.items().lang(LangItem::Drop) != Some(trait_id) {
        assume_for_all(&mut scope, types, projections, trait_id)?;
    }
    assume_implicit(&mut scope, types, item.id())?;

    let bound = scope.plain_bound(types, self_ty, trait_id)?;
    unwritten_impl(&scope, types, item.path(), bound, Origin::Derived, is_copy)
}

fn type_parameters(types: &mut Inference, item: &Item) -> Vec<Ty>
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { HasAll types.new.table result }
{
    let (parameters, mut found) = (item.generics().parameters(), Vec::new());
    for index in 0..parameters.len() {
        if matches!(parameters[index], Parameter::Type(_)) {
            found.push(types.leaf(Head::Parameter(checked::to_u32(index))));
        }
    }
    found
}

/// A projection that doesn't resolve yet is left out, as `T::Of<BTreeSet<K>>` is if `K` derives its
/// `Ord`. The fields come later, and report any real error.
fn push_projections<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    projections: &[Projection<'a>],
    found: &mut Vec<Ty>,
) -> Result<(), Error>
    requires ready { IsReady scope.old types.old }
    requires has { HasAll types.old.table found.old }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { HasAll types.new.table found.new }
{
    for index in 0..projections.len() {
        let projection = &projections[index];
        if !projection.lifetimes.is_empty() {
            continue;
        }
        match scope.ty(types, projection.ty) {
            Ok(ty) => push_open_parts(scope.items(), types, ty, found),
            Err((_, error)) if types.has_given_up() => return Err(error),
            Err(_) => scope.recover(Elision::Forbidden),
        }
    }
    Ok(())
}

/// `for<'a> T::Of<'a>: Trait`, for each projection that is under a `for<..>` and resolves.
fn assume_for_all<'a>(
    scope: &mut Scope<'a>,
    types: &mut Inference,
    projections: &[Projection<'a>],
    trait_id: ItemId,
) -> Result<(), Error>
    requires { IsReady scope.old types.old }
    ensures { Declares scope.old scope.new types.old types.new }
{
    for index in 0..projections.len() {
        match scope.bound_for_all(types, &projections[index], trait_id) {
            Ok(Some(condition)) => scope.assume(types, condition),
            Ok(None) => {}
            Err((_, error)) if types.has_given_up() => return Err(error),
            Err(_) => scope.recover(Elision::Forbidden),
        }
    }
    Ok(())
}

/// A bound may fix a projection, as `Item = Vec<U::Item>` does. Then this takes those in its value.
fn push_open_parts(items: &Items, types: &Inference, ty: Ty, found: &mut Vec<Ty>)
    requires ty { Has types.now.table ty }
    requires found { HasAll types.now.table found.old }
    ensures { HasAll types.now.table found.new }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if !matches!(types.head(part), Head::Part(_)) {
            walk.enter(without_witnesses(items, types, part));
        } else if !has_same(types, found, part) {
            found.push(part);
        }
    }
}

fn without_witnesses<'t>(items: &Items, types: &'t Inference, ty: Ty) -> &'t [Ty]
    requires { Has types.now.table ty }
    ensures { HasAll types.now.table result.now }
{
    let children = types.children(ty);
    match types.head(ty) {
        Head::Named(id) if let Some(item) = items.find(id) => {
            let count = item.generics().written_count();
            &children[..count.min(children.len())]
        }
        _ => children,
    }
}

/// The impl that states a marker's rule.
pub(super) fn derive_marker<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    module: ItemId,
    item: &'a Item,
    rule: &Rule,
) -> Result<Vec<Item>, Error>
    requires subjects { HasFirsts item.now.table rule.now.conditions }
    requires traits { HasTraits definitions.now.items }
    requires names { HasItsTraits definitions.now.items item.now }
    ensures { IfOk result (λ it. HaveTheirTraits definitions.now.items it) }
{
    let mut scope = Scope::new(definitions, module);
    scope.inherit(types, item);

    let own = scope.own_arguments(types);
    let self_ty = conditional_type(&mut scope, types, item, None, &[])?;
    assume_needs(&mut scope, types, &own, item, &rule.conditions)?;
    let bound = scope.plain_bound(types, self_ty, rule.marker)?;
    unwritten_impl(&scope, types, item.path(), bound, Origin::Derived, false)
}

fn assume_needs(
    scope: &mut Scope<'_>,
    types: &mut Inference,
    own: &Arguments,
    item: &Item,
    conditions: &[Condition],
) -> Result<(), Error>
    requires ready { IsReady scope.old types.old }
    requires subjects { HasFirsts item.now.table conditions.now }
    requires own { HasAll types.old.table own.now.terms }
    ensures { Declares scope.old scope.new types.old types.new }
{
    for index in 0..conditions.len() {
        let (ty, need) = conditions[index];
        let mut subject = own_type(types, own, item, ty);
        if let Some(part) = need.part {
            subject = types.make(Head::Part(part), &[], &[subject]);
        }
        let condition = scope.plain_bound(types, subject, need.trait_id)?;
        scope.assume(types, condition);
    }
    Ok(())
}

/// Assumes the conditions, and gives the type at its own parameters.
fn conditional_type(
    scope: &mut Scope<'_>,
    types: &mut Inference,
    item: &Item,
    asked_for: Option<LangItem>,
    conditions: &[(Ty, ItemId)],
) -> Result<Ty, Error>
    requires ready { IsReady scope.old types.old }
    requires subjects { HaveSubjects item.now conditions.now }
    requires names { HasItsTraits (items_of scope.old) item.now }
    ensures keeps { Declares scope.old scope.new types.old types.new }
    ensures has { IfOk result (Has types.new.table) }
{
    let own = scope.own_arguments(types);
    if scope.may_name_family(types) {
        scope.assume_bounds_of(types, item, None);
    } else if let Some(lang) = asked_for {
        let rival = root_of_laws(scope.items(), lang);
        scope.assume_bounds_of(types, item, rival);
    }
    assume_each(scope, types, &own, item, conditions)?;
    Ok(own.make(types, Head::Named(item.id())))
}

/// The dialect's implicit bounds, if this type's derives need them. They come after all the others.
fn assume_implicit(scope: &mut Scope<'_>, types: &mut Inference, id: ItemId) -> Result<(), Error>
    requires { IsReady scope.old types.old }
    ensures { Declares scope.old scope.new types.old types.new }
{
    if scope.definitions().bounded.derives.contains(&id) {
        scope.assume_drops(types)?;
        scope.assume_unconditional(types);
    }
    Ok(())
}

fn assume_each(
    scope: &mut Scope<'_>,
    types: &mut Inference,
    own: &crate::terms::Arguments,
    item: &Item,
    conditions: &[(Ty, ItemId)],
) -> Result<(), Error>
    requires ready { IsReady scope.old types.old }
    requires subjects { HaveSubjects item.now conditions.now }
    requires own { HasAll types.old.table own.now.terms }
    ensures { Declares scope.old scope.new types.old types.new }
{
    for index in 0..conditions.len() {
        let (ty, needed) = conditions[index];
        let subject = own_type(types, own, item, ty);
        let condition = scope.plain_bound(types, subject, needed)?;
        scope.assume(types, condition);
    }
    Ok(())
}

/// The impl of a `derive` has its type's bounds. A marker's or a future's doesn't.
fn asked_for(items: &Items, trait_id: ItemId, origin: Origin) -> Option<LangItem> {
    let lang = items.find(trait_id)?.lang();
    if matches!(origin, Origin::Derived) && crate::steps::is_derivable(lang) {
        lang
    } else {
        None
    }
}

/// The laws of a derived comparison hold only if each parameter has one `PartialEq`.
fn root_of_laws(items: &Items, derived: LangItem) -> Option<ItemId> {
    match derived {
        LangItem::Eq
        | LangItem::Hash
        | LangItem::Ord
        | LangItem::PartialEq
        | LangItem::PartialOrd => items.lang(LangItem::PartialEq),
        _ => None,
    }
}

/// The `Drop` that the Rust dialect gives a type, with the bounds that it gives any impl.
pub(crate) fn derive_implicit_drop<'a>(
    mut scope: Scope<'a>,
    types: &mut Inference,
    item: &'a Item,
    trait_id: ItemId,
) -> Result<Vec<Item>, Error>
    requires given { IsReady scope types.old }
    requires names { HasItsTraits (items_of scope) item.now }
    ensures keeps { Grows types.old.table types.new.table }
    ensures names { IfOk result (λ it. HaveTheirTraits (items_of scope) it) }
{
    scope.adopt(types, item);
    let own = scope.own_arguments(types);
    scope.assume_bounds_of(types, item, None);
    scope.assume_drops(types)?;
    scope.assume_unconditional(types);

    let self_ty = own.make(types, Head::Named(item.id()));
    let bound = scope.plain_bound(types, self_ty, trait_id)?;
    unwritten_impl(&scope, types, item.path(), bound, Origin::Derived, false)
}

/// An impl with this scope's parameters for the type at `type_path`, and then its methods.
pub(crate) fn unwritten_impl<'a>(
    scope: &Scope<'a>,
    types: &mut Inference,
    type_path: &FullName,
    bound: TraitBound,
    origin: Origin,
    is_copy: bool,
) -> Result<Vec<Item>, Error>
    requires ready { IsReady scope.now types.old }
    requires bound { IsBound (items_of scope.now) types.old.table bound }
    ensures keeps { Grows types.old.table types.new.table }
    ensures names { IfOk result (λ it. HaveTheirTraits (items_of scope.now) it) }
{
    let path = type_path.child(impl_name(scope.items().present(bound.trait_id).lang()).ok_or(
        Error::NotDerivable,
    )?);
    unwritten_impl_at(scope, types, path, bound, origin, is_copy)
}

/// The same, at this path.
pub(crate) fn unwritten_impl_at<'a>(
    scope: &Scope<'a>,
    types: &mut Inference,
    path: FullName,
    bound: TraitBound,
    origin: Origin,
    is_copy: bool,
) -> Result<Vec<Item>, Error>
    requires ready { IsReady scope.now types.old }
    requires bound { IsBound (items_of scope.now) types.old.table bound }
    ensures keeps { Grows types.old.table types.new.table }
    ensures names { IfOk result (λ it. HaveTheirTraits (items_of scope.now) it) }
{
    let declared = scope.items().present_trait(bound.trait_id);

    let mut defined = Vec::new();
    let mut members = Vec::new();
    for &id in declared.methods() {
        let (method, signature) = find_function(scope.items(), id).ok_or(Error::Unavailable)?;
        if !signature.has_body()
            || is_copy && scope.items().is_bulk_clone(id)
            || scope.items().drops_a_room(path.id())
        {
            let item = copied_method(scope, types, &path, bound, method, signature);
            members.push(item.id());
            add_item(&mut defined, item);
        }
    }

    let mut all = Vec::new();
    add_item(
        &mut all,
        impl_item(scope, types, path, bound, members, origin),
    );
    add_items(&mut all, defined);
    Ok(all)
}

pub(crate) fn impl_item(
    scope: &Scope<'_>,
    types: &Inference,
    path: FullName,
    bound: TraitBound,
    members: Vec<ItemId>,
    origin: Origin,
) -> Item
    requires ready { IsReady scope.now types.now }
    requires bound { IsBound (items_of scope.now) types.now.table bound }
    ensures { HasItsTraits (items_of scope.now) result }
{
    let (mut table, generics) = scope.export_alone(types);
    let self_ty = intern(types, types.child(bound.ty, 0), &mut table);
    let implements = intern_bound(types, bound, &mut table);
    let kind = ItemKind::Impl(Impl::new(self_ty, Some(implements), members, origin));
    scope.items().item_of(
        path,
        Visibility::Public,
        None,
        table.finish(),
        generics,
        kind,
    )
}

impl Definitions {
    /// Adds a header for each default method that an impl leaves out, in any crate. Proofs state it at
    /// that impl. It is no member of the impl, whose table has the default itself.
    /// The error comes with its impl.
    pub fn add_inherited(&mut self, pool: &pool::Pool) -> Result<(), (ItemId, Error)> {
        if !self.has_traits(pool) {
            return Err((ItemId::root(self.krate()), Error::DamagedInterface));
        }

        let mut types = Inference::new();
        for id in heirs_in(self.items()) {
            self.add_inherited_by(id, &mut types)
                .map_err(|error| (id, error))?;
        }
        Ok(())
    }

    fn add_inherited_by(&mut self, id: ItemId, types: &mut Inference) -> Result<(), Error>
        requires { HasTraits self.old.items }
        ensures { HasTraits self.new.items }
    {
        let Some(item) = self.items().find_known(id) else {
            return Ok(());
        };
        let module = match self.home(id) {
            Some(home) => home.module,
            None => ItemId::root(item.krate()),
        };

        let wanted = Unwritten {
            required: false,
            defaults: true,
            finish: None,
            is_compiled: false,
        };
        types.clear();
        let methods = unwritten_methods(self, types, module, item, wanted);
        for method in &methods {
            self.add_beside(id, method)?;
        }
        Ok(())
    }

    /// It belongs to the same crate as its impl.
    fn add_beside(&mut self, owner: ItemId, method: &Item) -> Result<(), Error>
        requires { HasItsTraits self.old.items method.now }
        ensures { Gains self.old.items self.new.items }
    {
        if let Some(Home { module, .. }) = self.home(owner) {
            let owner = Some(owner);
            return self.define(method.clone(), Home { module, owner });
        }
        if self.items().find_known(method.id()).is_some() {
            return Err(Error::IdCollision);
        }
        self.put(method.clone());
        Ok(())
    }
}

/// The impls of closures, futures and opaque types are proved with their functions.
fn heirs_in(items: &Items) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for item in items.all() {
        if let ItemKind::Impl(it) = item.kind()
            && matches!(it.origin(), Origin::Written | Origin::Derived)
        {
            ids.push(item.id());
        }
    }
    ids
}

/// Some of the methods that an impl leaves out.
#[derive(Clone, Copy)]
pub(crate) struct Unwritten {
    required: bool,
    defaults: bool,
    /// `Future`'s `finish`, which the Rust dialect doesn't write.
    finish: Option<ItemId>,
    /// Otherwise only proofs see it.
    is_compiled: bool,
}

impl Unwritten {
    /// Those that get a function of the impl's own, if any do.
    ///
    /// A table's entry for a default has the trait's arguments, and a call through it faults if one is
    /// a projection beyond the build's depth. No bound rules that out. So such an impl gets a function
    /// that calls the default, and aborts instead.
    pub(crate) fn compiled_for(
        definitions: &Definitions,
        module: ItemId,
        item: &Item,
        it: &Impl,
    ) -> Option<Self> {
        let (required, defaults) = (it.origin() == Origin::Derived, projects(item, it));
        let finish = implicit_finish(definitions, module, item, it);
        if required || defaults || finish.is_some() {
            Some(Unwritten {
                required,
                defaults,
                finish,
                is_compiled: true,
            })
        } else {
            None
        }
    }

    fn has(self, id: ItemId, signature: &Signature) -> bool {
        if signature.has_body() {
            self.defaults
        } else {
            self.required || self.finish == Some(id)
        }
    }
}

/// Where types derive `Drop`, finishing a future drops it, unless its impl says otherwise.
fn implicit_finish(
    definitions: &Definitions,
    module: ItemId,
    item: &Item,
    it: &Impl,
) -> Option<ItemId> {
    let future = definitions.items().lang(LangItem::Future)?;
    let is_wanted = it.origin() == Origin::Written
        && definitions.items().implemented_by(item.id()) == Some(future)
        && definitions.settings_of(module).implicit_drop;
    is_wanted.then_some(future.child("finish"))
}

/// Whether `Self` or another of the trait's arguments has a part of a witness in it.
fn projects(item: &Item, it: &Impl) -> bool {
    let table = item.own_table();
    if let Some(header) = it.implements()
        && table.has(header)
    {
        for &argument in table.children_at(header) {
            if !matches!(table.head_at(argument), Head::Binding(_)) && has_part(table, argument) {
                return true;
            }
        }
    }
    false
}

fn has_part(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if let Head::Part(_) = table.head_at(part) {
            return true;
        }
        walk.enter(table.children_at(part));
    }
    false
}

/// A header for each such method of its trait that an impl leaves out.
pub(crate) fn unwritten_methods<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    module: ItemId,
    item: &'a Item,
    wanted: Unwritten,
) -> Vec<Item>
    requires given { IsOneOf definitions.now.items item.now }
    requires traits { HasTraits definitions.now.items }
    ensures { HaveTheirTraits definitions.now.items result }
{
    let (items, mut methods) = (definitions.items(), Vec::new());
    let Some(header) = items.header_bound(item) else {
        return methods;
    };

    for &id in items.present_trait(header.0).methods() {
        if let Some(method) = unwritten_method(definitions, types, module, item, header, id, wanted)
        {
            add_item(&mut methods, method);
        }
    }
    methods
}

fn unwritten_method<'a>(
    definitions: &'a Definitions,
    types: &mut Inference,
    module: ItemId,
    item: &'a Item,
    header: (ItemId, Ty),
    id: ItemId,
    wanted: Unwritten,
) -> Option<Item>
    requires given { IsOneOf definitions.now.items item.now }
    requires traits { HasTraits definitions.now.items }
    requires header { HasTrait definitions.now.items header.0 × Has item.now.table header.1 }
    ensures keeps { Grows types.old.table types.new.table }
    ensures names { IfSome result (HasItsTraits definitions.now.items) }
{
    // Closing the items reports a method that is missing.
    let (declared, signature) = find_function(definitions.items(), id)?;
    let items = definitions.items();
    let is_wanted = if items.is_supplied(id) {
        wanted.is_compiled && (wanted.defaults || items.answers_by_fields(item))
    } else {
        wanted.has(id, signature)
    };
    if !is_wanted || has_member(item, declared.name()) {
        return None;
    }

    let mut scope = Scope::new(definitions, module);
    scope.inherit(types, item);
    scope.enter(types, item);
    let own = scope.own_arguments(types);
    let bound = own.apply_bound(types, item.own_table(), header);
    Some(copied_method(&scope, types, item.path(), bound, declared, signature))
}

fn has_member(item: &Item, name: &str) -> bool {
    matches!(item.kind(), ItemKind::Impl(it) if it.members().contains(&item.id().child(name)))
}

/// A table starts with its parameters.
fn own_type(types: &mut Inference, own: &crate::terms::Arguments, item: &Item, ty: Ty) -> Ty
    requires own { HasAll types.old.table own.now.terms }
    requires ty { ty.index < max (parameter_count item.now) (count item.now.table) }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    if (ty.index() as usize) < item.generics().parameters().len() {
        return types.leaf(Head::Parameter(ty.index()));
    }
    own.apply(types, item.table(), ty)
}

fn find_function(items: &Items, id: ItemId) -> Option<(&Item, &Signature)>
    ensures keeps { IfSome result (λ it. it.0.now.kind ≡ function_kind it.1.now) }
    ensures names { HasTraits items.now → IfSome result (λ it. HasItsTraits items.now it.0.now) }
{
    let item = items.find_known(id)?;
    match item.kind() {
        ItemKind::Function(signature) => Some((item, signature)),
        _ => None,
    }
}

fn impl_name(lang: Option<LangItem>) -> Option<&'static str> {
    Some(match lang? {
        LangItem::Clone => "impl-Clone",
        LangItem::Copy => "impl-Copy",
        LangItem::Default => "impl-Default",
        LangItem::Drop => "impl-Drop",
        LangItem::Eq => "impl-Eq",
        LangItem::Future => "impl-Future",
        LangItem::Hash => "impl-Hash",
        LangItem::LooseEq => "impl-LooseEq",
        LangItem::LooseHash => "impl-LooseHash",
        LangItem::LooseOrd => "impl-LooseOrd",
        LangItem::LoosePartialEq => "impl-LoosePartialEq",
        LangItem::LoosePartialOrd => "impl-LoosePartialOrd",
        LangItem::Ord => "impl-Ord",
        LangItem::PartialEq => "impl-PartialEq",
        LangItem::PartialOrd => "impl-PartialOrd",
        LangItem::Send => "impl-Send",
        LangItem::Sync => "impl-Sync",
        LangItem::Unpin => "impl-Unpin",
        _ => return None,
    })
}

fn copied_method<'a>(
    impl_scope: &Scope<'a>,
    types: &mut Inference,
    impl_path: &FullName,
    bound: TraitBound,
    declared: &'a Item,
    signature: &Signature,
) -> Item
    requires ready { IsReady impl_scope.now types.old }
    requires bound { IsBound (items_of impl_scope.now) types.old.table bound }
    requires is_function { declared.now.kind ≡ function_kind signature.now }
    requires names { HasItsTraits (items_of impl_scope.now) declared.now }
    ensures keeps { Grows types.old.table types.new.table }
    ensures names { HasItsTraits (items_of impl_scope.now) result }
{
    let mut scope = impl_scope.for_member();
    let own = scope.own_arguments(types);
    let witness = own.make(types, Head::Impl(impl_path.id()));

    let mut arguments = Arguments::of_trait(types, bound.ty, witness);

    for name in declared
        .generics()
        .lifetimes()
        .iter()
        .skip(arguments.lifetimes.len())
    {
        arguments.lifetimes.push(scope.add_lifetime(name.as_str()));
    }

    scope.add_fact(types, Fact::new(bound, witness));
    scope.copy_generics(types, declared, &mut arguments);
    let instance = scope.copy_type(types, &arguments, declared.own_table(), signature.ty());

    let (mut table, generics) = scope.export(types);
    let ty = intern(types, instance, &mut table);

    let derived = Signature::new(
        Owner::Impl(impl_path.id()),
        signature.receiver(),
        ty,
        Implementation::Derived,
        false,
        Inline::Unmarked,
    );
    let kind = ItemKind::Function(derived.with_const(signature.is_const()));
    scope.items().item_of(
        impl_path.child(declared.name()),
        Visibility::Public,
        None,
        table.finish(),
        generics,
        kind,
    )
}
