// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ghost members of a derived comparison or hash. core's `specs/Derive.antt` makes them from the type's
//! shape, and proves their laws.
//!
//! Each method is proved to return what its member says, which is the only check of this.

mod copies;
pub(super) mod cycles;
mod recursive;

use crate::data::clones::{clones_by_copy, clones_given_to, is_for_copy};
use crate::data::values::field_name;
use crate::data::{Ring, built_in, has_recursive_reader};
use crate::names::{Library, Named, apply_all, list, name_of};
use crate::scope::{Arguments, Form, Region, Scope, Shape, Value};
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use crate::{Error, Feature, Summaries};
use antt::Term;
use base::{ItemId, ItemPath, Name, checked};
use std::collections::BTreeMap;
use types::{
    BoundRef, ClosedItems, DataRef, Field, Head, ItemKind, LangItem, Origin, ParameterRef, PartRef,
    ProofView, TraitImplRef, TraitRef, TypeRef, Variant,
};

/// Whether an impl's members go by its type's fields.
pub fn goes_by_fields(it: TraitImplRef<'_>) -> bool {
    it.implementation.get().origin() == Origin::Derived
        && matches!(
            it.bound.of.item().lang(),
            Some(
                LangItem::Clone
                    | LangItem::Default
                    | LangItem::PartialEq
                    | LangItem::Eq
                    | LangItem::PartialOrd
                    | LangItem::Ord
                    | LangItem::Hash
            )
        )
}

/// The module that has the members and the lemmas for a derived trait.
pub fn deriving_module(of: TraitRef<'_>) -> ItemPath {
    Library::Specs.path(of.item().krate()).child("Derive")
}

/// Defines `derived`, a record with each member, and `steps` for the method's proof.
pub(crate) fn define_derived<'a>(
    written: &Written<'a>,
    it: TraitImplRef<'a>,
    stated: &mut Stated,
) -> Result<(), Error> {
    let (of, mut terms) = (it.bound.of, Terms::new(written.item)?);
    let (own, binders) = (terms.scope.own(), terms.bind(Selection::Plain, 0)?);
    let whole = terms.scope.evaluate(it.bound.subject, &own)?;

    let data = whole.as_data();
    let is_supported = match data {
        Some(ty) => can_derive(written.summaries, ty),
        None => whole.shape() == Shape::Built(Head::Tuple),
    };
    if !is_supported {
        return Err(Error::Unsupported(Feature::DeriveOnType));
    }

    // Its laws are about its supertraits' members too.
    let witness = terms.scope.witness_of(it, own.clone());
    for (_, above) in &with_supertraits(&mut terms.scope, witness)? {
        if !matches!(above.as_impl(), Some(other) if other.get().origin() == Origin::Derived) {
            return Err(Error::Unsupported(Feature::DeriveOverWritten));
        }
    }

    let Seen {
        shape,
        view,
        positions,
    } = match data {
        Some(ty) => see_data(written, &mut terms, of, &whole, ty, stated)?,
        None => see_tuple(written.summaries, &mut terms, of, &whole)?,
    };
    if let Some(ty) = data
        && let Some(ring) = Ring::of(ty)
    {
        let positions = if of.item().lang() == Some(LangItem::Hash) {
            Some(positions.len())
        } else {
            None
        };
        let mut deriving = recursive::Deriving {
            written,
            terms,
            of,
            ty,
            whole,
            ring,
            positions,
        };
        return deriving.define(list(shape), stated);
    }

    let (module, name) = (deriving_module(of), of.item().name());
    written.define(
        stated,
        Library::Contracts,
        "shape",
        terms.bind(Selection::Plain, 0)?,
        Term::global(&module, "Shape").apply(Term::global(&module, &format!("Has-{name}"))),
        list(shape),
    );
    let named = terms.cite(
        Library::Contracts,
        written.item,
        "shape",
        &own,
        Selection::Plain,
    )?;

    let mut arguments = vec![terms.value_type(&whole)?, named, view];
    if of.item().lang() == Some(LangItem::Hash) {
        arguments.push(list(positions));
    }

    written.define(
        stated,
        Library::Contracts,
        "derived",
        binders,
        Term::global(&module, &format!("Derived-{name}")).apply(terms.value_type(&whole)?),
        apply_all(Term::global(&module, &format!("derive-{name}")), arguments),
    );

    for method in &of.methods() {
        let derived = terms.cite(
            Library::Contracts,
            written.item,
            "derived",
            &own,
            Selection::Plain,
        )?;
        written.define(
            stated,
            Library::Contracts,
            &format!("{}-steps", method.item().name()),
            terms.bind(Selection::Plain, 0)?,
            Term::global(&module, &format!("Steps-{name}")).apply(terms.value_type(&whole)?),
            Term::project(derived, "steps"),
        );
    }
    Ok(())
}

/// How a derive sees a type.
#[derive(Drop)]
struct Seen {
    /// Each variant's fields.
    shape: Vec<Term>,
    /// A function from the type's values to those of the shape.
    view: Term,
    positions: Vec<Term>,
}

fn see_data<'a>(
    written: &Written<'a>,
    terms: &mut Terms<'a>,
    of: TraitRef<'a>,
    whole: &Value<'a>,
    ty: DataRef<'a>,
    stated: &mut Stated,
) -> Result<Seen, Error> {
    let own = terms.scope.own();
    let (module, mut shape, mut cases) = (deriving_module(of), Vec::new(), Named::new());
    let (variants, mut positions) = (variants_in_order(ty), Vec::new());
    for (position, variant, fields) in &variants {
        let mut row = Vec::new();
        for (_, field) in fields {
            let field = terms.scope.evaluate(*field, &whole.arguments())?;
            row.push(describe_field(written.summaries, terms, of, &field)?);
        }

        let named = terms.cite(
            Library::Contracts,
            written.item,
            "shape",
            &own,
            Selection::Plain,
        )?;
        let at_rank = Term::global(&module, "at_rank")
            .apply(named)
            .apply(Term::Number(shape.len() as u64));
        cases.push(variant.name(), as_sum(at_rank, ty, fields));
        shape.push(list(row));
        positions.push(Term::Number(*position as u64));
    }

    // An enum with no variants has one value, as if it had one empty variant.
    if variants.is_empty() {
        shape.push(list(Vec::new()));
    }

    let view = if stated.described.contains(&ty.id()) {
        stated.derives_on_models.push(written.location());
        from_model(&module, ty, &variants)
    } else if ty.get().is_enum()
        && (variants.is_empty() || matches!(variants.as_slice(), [only] if only.2.is_empty()))
    {
        // The method learns nothing from matching on that variant.
        Term::lambda("_", as_sum(Term::global(&module, "inl"), ty, &[]))
    } else if ty.get().is_enum() {
        Term::Cases(constructors(ty), Box::new(cases.into_fields()))
    } else {
        let (_, _, fields) = variants
            .first()
            .ok_or(Error::Unsupported(Feature::DeriveOnType))?;
        as_sum(Term::global(&module, "inl"), ty, fields)
    };
    Ok(Seen {
        shape,
        view,
        positions,
    })
}

fn see_tuple<'a>(
    summaries: &Summaries,
    terms: &mut Terms<'a>,
    of: TraitRef<'a>,
    whole: &Value<'a>,
) -> Result<Seen, Error> {
    let (fields, mut row) = (whole.arguments().values, Vec::new());
    for field in &fields {
        row.push(describe_field(summaries, terms, of, field)?);
    }

    let mut term = Named::new().into_record();
    for index in (0..fields.len()).rev() {
        let value = part_of_tuple("this-value", index, fields.len());
        term = Term::Pair(Box::new(value), Box::new(term));
    }
    Ok(Seen {
        shape: vec![list(row)],
        view: Term::lambda(
            "this-value",
            Term::global(&deriving_module(of), "inl").apply(term),
        ),
        positions: vec![Term::Number(0)],
    })
}

pub(super) fn part_of_tuple(variable: &str, index: usize, count: usize) -> Term {
    let mut part = Term::Variable(Name::new(variable));
    for step in &crate::tuple_path(index, count) {
        part = Term::project(part, step);
    }
    part
}

/// The module that has an enum's constructors.
pub fn constructors(ty: DataRef<'_>) -> ItemPath {
    let item = ty.item();
    if matches!(
        item.lang(),
        Some(LangItem::Option | LangItem::Poll | LangItem::Result)
    ) {
        return ItemPath::root("RattleGenerated").child("Prelude");
    }
    Library::Values.path(item.krate())
}

/// No proof is generated through an `impl Owns`, and a recursive type's laws take an induction.
fn can_derive(summaries: &Summaries, ty: DataRef<'_>) -> bool {
    ty.get().proof_view() != ProofView::Custom
        && built_in(ty.item().lang()).is_none()
        && (ty.get().proof_view() == ProofView::Plain || !has_recursive_reader(summaries, ty))
        && !summaries.is_unseen(ty.id())
}

/// Each variant with its position, in order of discriminants, and its fields as they are written.
pub fn variants_in_order<'a>(
    ty: DataRef<'a>,
) -> Vec<(u32, &'a Variant, Vec<(&'a Field, TypeRef<'a>)>)> {
    let (mut all, mut numbers) = (Vec::new(), discriminants(ty).into_iter());
    for (variant, mut fields) in ty.variants_with_fields() {
        let position = checked::to_u32(all.len());
        fields.sort_by_key(|it| it.0.position());
        all.push((numbers.next().unwrap_or(0), (position, variant, fields)));
    }

    all.sort_by_key(|it| it.0);
    all.into_iter().map(|(_, it)| it).collect()
}

/// Of each variant, as they are written.
pub fn discriminants(ty: DataRef<'_>) -> Vec<i128> {
    let (definition, table) = (ty.get(), ty.item().types());
    let (mut all, mut discriminant) = (Vec::new(), 0i128);
    for _ in definition.variants() {
        let position = checked::to_u32(all.len());
        if let Some(written) = definition
            .discriminants()
            .iter()
            .find(|it| it.0 == position)
            && let Some(value) = table.iter().find(|it| it.get() == written.1)
            && let Head::Number(bits) = value.head()
        {
            discriminant = definition
                .tag()
                .unwrap_or(types::IntTy::Isize)
                .value_of(bits);
        }
        all.push(discriminant);
        discriminant = discriminant.wrapping_add(1);
    }
    all
}

/// A function from a struct, or from a variant's fields, to their place in a sum of products.
fn as_sum(into_sum: Term, ty: DataRef<'_>, fields: &[(&Field, TypeRef<'_>)]) -> Term {
    let (is_enum, mut term) = (ty.get().is_enum(), Named::new().into_record());
    for (field, _) in fields.iter().rev() {
        let value = if is_enum {
            Term::Variable(Name::new(&format!("this-field-{}", field.position())))
        } else {
            Term::project(Term::Variable(Name::new("this-value")), &field_name(field))
        };
        term = Term::Pair(Box::new(value), Box::new(term));
    }

    term = into_sum.apply(term);
    if !is_enum {
        return Term::lambda("this-value", term);
    }

    for (field, _) in fields.iter().rev() {
        term = Term::lambda(&format!("this-field-{}", field.position()), term);
    }
    term
}

/// Like `as_sum`, from a type's model. It is the `NAME-fields` of `specs/`, or else takes a struct's model for
/// its one field, or for a record or a tuple like the struct. If that reads them wrongly, the method has no proof.
fn from_model(
    module: &ItemPath,
    ty: DataRef<'_>,
    variants: &[(u32, &Variant, Vec<(&Field, TypeRef<'_>)>)],
) -> Term {
    let item = ty.item();
    let specs = Library::Specs.path(item.krate());
    let written = Term::global(&specs, &format!("{}-fields", name_of(item.path())));
    let ([(_, _, fields)], false) = (variants, ty.get().is_enum()) else {
        return written;
    };

    let count = fields.iter().filter(|it| !is_phantom(it.1)).count();
    let (mut term, mut index) = (Named::new().into_record(), count);
    for (field, field_type) in fields.iter().rev() {
        let mut value = Named::new().into_record();
        if !is_phantom(*field_type) {
            index = index.saturating_sub(1);
            value = Term::Variable(Name::new("this-value"));
            if count > 1 {
                let is_named = field_name(field).as_str() == field.name();
                let part = if is_named {
                    field_name(field)
                } else {
                    format!("{index}")
                };
                value = Term::project(value, &part);
            }
        }
        term = Term::Pair(Box::new(value), Box::new(term));
    }

    let by_default = Term::lambda("this-value", Term::global(module, "inl").apply(term));
    Term::OrElse(Box::new(written), Box::new(by_default))
}

fn is_phantom(ty: TypeRef<'_>) -> bool {
    matches!(ty.head_ref(), types::HeadRef::Named(it) if it.item().lang() == Some(LangItem::PhantomData))
}

/// A field's values, its members for this trait, and what its supertraits' methods return.
fn describe_field<'a>(
    summaries: &Summaries,
    terms: &mut Terms<'a>,
    of: TraitRef<'a>,
    field: &Value<'a>,
) -> Result<Term, Error> {
    let described = Named::new().with("Value", terms.value_type(field)?);
    Ok(
        described
            .with("has", members_of(summaries, terms, of, field)?)
            .into_record(),
    )
}

fn members_of<'a>(
    summaries: &Summaries,
    terms: &mut Terms<'a>,
    of: TraitRef<'a>,
    field: &Value<'a>,
) -> Result<Term, Error> {
    let plain = super::phantoms::for_derive(&mut terms.scope, of, field);
    let (witness, mut has) = (find_impl(&mut terms.scope, of, &plain)?, Named::new());
    for (above, witness) in &with_supertraits(&mut terms.scope, witness)? {
        for member in summaries.required(above.id())?.ghosts.as_slice() {
            let name = member.name.as_str();
            if above.id() == of.id() || above.methods().iter().any(|it| it.item().name() == name) {
                has.push(name, Term::project(terms.members(witness)?, name));
            }
        }
    }
    Ok(has.into_record())
}

/// Where two paths lead to one trait, this takes the first, as a trait's own laws do.
fn with_supertraits<'a>(
    scope: &mut Scope<'a>,
    witness: Value<'a>,
) -> Result<Vec<(TraitRef<'a>, Value<'a>)>, Error> {
    let (mut found, mut pending) = (Vec::<(TraitRef<'a>, Value<'a>)>::new(), vec![witness]);
    while let Some(next) = pending.pop() {
        let (of, _) = scope.bound_of(&next)?;
        if of.get().is_marker() || found.iter().any(|it| it.0.id() == of.id()) {
            continue;
        }

        for (index, part) in of.parts().iter().enumerate().rev() {
            if let PartRef::Witness(_) = part {
                pending.push(scope.part(&next, checked::to_u32(index))?);
            }
        }
        found.push((of, next));
    }
    Ok(found)
}

/// An impl whose arguments are still being found.
#[derive(Drop)]
struct Open<'a> {
    it: TraitImplRef<'a>,
    /// Its type parameters, each with its index.
    matched: Vec<(u32, Value<'a>)>,
    at: Arguments<'a>,
}

/// The arguments of a trait whose witness is wanted.
#[derive(Drop)]
struct Wanted<'a> {
    subject: Value<'a>,
    /// A derived trait lists none, as each of its arguments is the subject.
    listed: Vec<Value<'a>>,
}

impl<'a> Wanted<'a> {
    fn for_type(ty: &Value<'a>) -> Self {
        Wanted {
            subject: ty.clone(),
            listed: Vec::new(),
        }
    }

    fn for_bound(
        scope: &mut Scope<'a>,
        bound: BoundRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Self, Error> {
        let mut listed = Vec::new();
        for argument in bound.ty.children() {
            listed.push(scope.evaluate(argument, at)?);
        }
        Ok(Wanted {
            subject: scope.evaluate(bound.subject, at)?,
            listed,
        })
    }

    fn argument(&self, index: usize) -> Value<'a> {
        match self.listed.get(index) {
            Some(listed) => listed.clone(),
            None => self.subject.clone(),
        }
    }

    fn is_each_of(&self, arguments: &[Value<'a>]) -> bool {
        for (index, argument) in arguments.iter().enumerate() {
            if !argument.is_same_type(&self.argument(index)) {
                return false;
            }
        }
        true
    }
}

/// The first bound or unnamed impl that fits. If the method calls another, its proof fails.
pub(super) fn find_impl<'a>(
    scope: &mut Scope<'a>,
    of: TraitRef<'a>,
    ty: &Value<'a>,
) -> Result<Value<'a>, Error> {
    find_fitting(scope, of, ty, None)
}

/// Each trait's impls.
pub(crate) type Impls = BTreeMap<ItemId, Vec<ItemId>>;

pub(super) fn list_impls(items: ClosedItems<'_>) -> Impls {
    let mut impls = Impls::new();
    for item in items.get().all() {
        if matches!(item.kind(), ItemKind::Impl(_))
            && let Some(it) = crate::scope::find_impl(items, item.id())
        {
            impls.entry(it.bound.of.id()).or_default().push(item.id());
        }
    }
    impls
}

/// The same, if no other of these fits at any step, even a named one. So the method calls this one.
pub(super) fn find_only_impl<'a>(
    scope: &mut Scope<'a>,
    of: TraitRef<'a>,
    ty: &Value<'a>,
    impls: &Impls,
) -> Result<Value<'a>, Error> {
    find_fitting(scope, of, ty, Some(impls))
}

fn find_fitting<'a>(
    scope: &mut Scope<'a>,
    of: TraitRef<'a>,
    ty: &Value<'a>,
    only_of: Option<&Impls>,
) -> Result<Value<'a>, Error> {
    let wanted = Wanted::for_type(ty);
    if let Some(witness) = find_bound(scope, of, &wanted) {
        return Ok(witness);
    }

    let (mut open, mut waiting) = (open_impl(scope, of, &wanted, only_of)?, Vec::new());
    while waiting.len() < scope.items().get().limits().search_depth() as usize {
        let index = open.at.values.len();
        let value = match open
            .it
            .implementation
            .item()
            .parameters()
            .get(index)
            .copied()
        {
            None => {
                let Open { it, at, .. } = open;
                let found = scope.witness_of(it, at);
                let copied = copying_arrays(scope, of, found)?;
                let witness = copies::dropping_copies(scope, of, ty, copied)?;
                let Some(outer) = waiting.pop() else {
                    return Ok(witness);
                };
                open = outer;
                witness
            }
            // A marker has no members, so nothing reads its witness.
            Some(ParameterRef::Witness(bound)) if bound.of.get().is_marker() => ty.clone(),
            Some(ParameterRef::Witness(bound)) => {
                let inner = Wanted::for_bound(scope, bound, &open.at)?;
                let Some(witness) = find_bound(scope, bound.of, &inner) else {
                    waiting.push(std::mem::replace(
                        &mut open,
                        open_impl(scope, bound.of, &inner, only_of)?,
                    ));
                    continue;
                };
                witness
            }
            Some(_) => match open.matched.iter().find(|it| it.0 as usize == index) {
                Some((_, value)) => value.clone(),
                None => return Err(Error::Unsupported(Feature::DeriveOnField)),
            },
        };
        open.at.values.push(value);
    }
    Err(Error::AtSearchLimit)
}

/// As for the solver, a written bound comes before any bound's supertraits.
fn find_bound<'a>(scope: &Scope<'a>, of: TraitRef<'a>, wanted: &Wanted<'a>) -> Option<Value<'a>> {
    let mut nearest: Option<(usize, Value<'a>)> = None;
    for witness in scope.assumed() {
        if matches!(witness.form(), Form::Assumed(other) if other.id() == of.id())
            && wanted.is_each_of(witness.others())
        {
            let depth = scope.depth_of_bound(&witness);
            if !matches!(&nearest, Some((least, _)) if *least <= depth) {
                nearest = Some((depth, witness));
            }
        }
    }
    let (_, witness) = nearest?;
    Some(witness)
}

fn open_impl<'a>(
    scope: &Scope<'a>,
    of: TraitRef<'a>,
    wanted: &Wanted<'a>,
    only_of: Option<&Impls>,
) -> Result<Open<'a>, Error> {
    let mut fitting = match only_of {
        Some(impls) => fitting_among(scope, impls.get(&of.id()).map_or(&[], |it| it), wanted),
        None => fitting_impls(scope, of.id(), wanted),
    };
    if matches!(of.item().lang(), Some(LangItem::Clone | LangItem::Drop)) {
        // The impl for `Copy` types fits all of them. Only the solver can choose among others.
        let is_concrete =
            matches!(wanted.subject.shape(), Shape::Built(head) if !matches!(head, Head::Dyn | Head::Part(_)));
        if fitting.len() > 1 || !is_concrete {
            fitting.retain(|it| !is_for_any_copy(it.it));
        }
        if fitting.len() > 1 {
            fitting.clear();
        }
    } else if only_of.is_some() && fitting.len() > 1 {
        fitting.clear();
    }

    for mut open in fitting {
        let item = open.it.implementation.item();
        if !item.get().is_named_impl() {
            // It is at the level of the impl that uses it.
            if of.item().lang() == Some(LangItem::Drop)
                && item.generics().levels().len() == 1
                && let Some(own) = crate::scope::find_impl(scope.items(), scope.item().id())
            {
                set_level(&mut open.at, crate::Level::own(own.bound.ty.level(0)));
            }
            return Ok(open);
        }
    }
    Err(Error::Unsupported(Feature::DeriveOnField))
}

fn set_level(at: &mut Arguments<'_>, level: crate::Level) {
    at.levels = vec![level];
}

fn is_for_any_copy(it: TraitImplRef<'_>) -> bool {
    matches!(
        it.implementation.item().lang(),
        Some(LangItem::CloneForCopy | LangItem::DropForCopy)
    )
}

/// Whether it is for any `F: FnPtr`, and this type isn't known to be one.
fn needs_function_pointer(it: TraitImplRef<'_>, subject: &Value<'_>) -> bool {
    matches!(
        it.implementation.item().lang(),
        Some(
            LangItem::DebugForFnPtr
                | LangItem::PointerForFnPtr
                | LangItem::PartialEqForFnPtr
                | LangItem::EqForFnPtr
                | LangItem::PartialOrdForFnPtr
                | LangItem::OrdForFnPtr
                | LangItem::HashForFnPtr
        )
    ) && !matches!(subject.shape(), Shape::Built(Head::Function { .. }))
}

fn fitting_impls<'a>(scope: &Scope<'a>, of: ItemId, wanted: &Wanted<'a>) -> Vec<Open<'a>> {
    let mut impls = Vec::new();
    for item in scope.items().get().all() {
        if matches!(item.kind(), ItemKind::Impl(_))
            && let Some(it) = crate::scope::find_impl(scope.items(), item.id())
            && it.bound.of.id() == of
        {
            impls.push(item.id());
        }
    }
    fitting_among(scope, &impls, wanted)
}

fn fitting_among<'a>(scope: &Scope<'a>, impls: &[ItemId], wanted: &Wanted<'a>) -> Vec<Open<'a>> {
    let mut fitting = Vec::new();
    for id in impls {
        if let Some(it) = crate::scope::find_impl(scope.items(), *id)
            && !needs_function_pointer(it, &wanted.subject)
            && let Some(matched) = match_header(it, wanted)
        {
            let (mut at, item) = (Arguments::none(), it.implementation.item());
            at.regions = vec![Region::Static; item.generics().lifetimes().len()];
            fitting.push(Open { it, matched, at });
        }
    }
    fitting
}

/// Elaboration copies a `Copy` array, if each `Clone` of what it holds is core's, or derived as a copy.
fn copying_arrays<'a>(
    scope: &mut Scope<'a>,
    of: TraitRef<'a>,
    witness: Value<'a>,
) -> Result<Value<'a>, Error> {
    if !matches!(witness.as_impl(), Some(it) if it.item().lang() == Some(LangItem::CloneForArray))
        || copies::holds_witness_by_parts(scope, of)
    {
        return Ok(witness);
    }

    let (copy, mut pending) = (scope.lang_item(LangItem::Copy)?, clones_given_to(&witness));
    while let Some(next) = pending.pop() {
        if is_for_copy(&next) {
            continue;
        }

        let ty = scope.part(&next, 0)?;
        let is_in_core = matches!(next.as_impl(), Some(it) if it.item().krate() == copy.krate());
        let is_derived_copy =
            matches!(next.as_impl(), Some(it) if it.get().origin() == Origin::Derived)
                && matches!(ty.as_data(), Some(it) if clones_by_copy(it));
        if !(is_in_core || is_derived_copy)
            || (ty.as_data().is_some()
                && fitting_impls(scope, copy.id(), &Wanted::for_type(&ty)).is_empty())
        {
            return Ok(witness);
        }
        pending.append(&mut clones_given_to(&next));
    }

    let for_copy = scope.lang_item(LangItem::CloneForCopy)?;
    let it = crate::scope::find_impl(scope.items(), for_copy.id()).ok_or(Error::Unsupported(
        Feature::DeriveOnField,
    ))?;
    let (array, mut at) = (scope.part(&witness, 0)?, Arguments::none());
    at.values.push(array.clone());
    at.values.push(array);
    Ok(scope.witness_of(it, at))
}

/// What each of an impl's parameters is, if the impl is the one wanted.
fn match_header<'a>(it: TraitImplRef<'a>, wanted: &Wanted<'a>) -> Option<Vec<(u32, Value<'a>)>> {
    let (mut matched, mut pending) = (Vec::<(u32, Value<'a>)>::new(), Vec::new());
    for argument in it.bound.ty.children() {
        // The impl decides its associated types.
        if !matches!(argument.head(), Head::Binding(_)) {
            pending.push((argument, wanted.argument(pending.len())));
        }
    }

    while let Some((pattern, value)) = pending.pop() {
        if let Head::Parameter(index) = pattern.head() {
            if matched
                .iter()
                .any(|it| it.0 == index && !it.1.is_same_type(&value))
            {
                return None;
            }
            matched.push((index, value));
            continue;
        }

        let parts = value.arguments().values;
        if value.shape() != Shape::Built(pattern.head())
            || parts.len() != pattern.children().len()
        {
            return None;
        }
        for (inner, part) in pattern.children().zip(parts.iter()) {
            pending.push((inner, part.clone()));
        }
    }
    Some(matched)
}
