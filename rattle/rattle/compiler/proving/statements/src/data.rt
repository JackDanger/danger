// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Structs and enums. Each gets these definitions, after its own name:
//!
//! | Part | What it is |
//! |---|---|
//! | `Value` | What a clause sees, over its type parameters' values. |
//! | `make-Some` | The value of a variant, from its fields'. A struct's variant has the struct's name. |
//! | `invariant` | Its ghost fields, of a value that is a record of its fields. This one also takes its const parameters. |
//! | `invariant-Some` | For any other type, a variant's ghost fields, of its real ones. |
//! | `holds` | Those, of a model. |
//! | `Bounds`, `kept_invariants` | Its bounds' members, and what its name keeps of them. See `data/kept.rt`. |
//! | `name` | Its `Name`. This one is in the `Values` library, so a clause can write `types.Job-name`. |
//! | `source` | Its `SourceType`. |
//! | `type` | Its `DataType`, given its MIR. |
//! | `ownership` | The `Use` that says what it owns. |
//! | `facts` | What its impl says of every value, with `facts-law` and `facts-use`. |
//! | `threads-rule` | When it is `Send` and `Sync`. |
//!
//! An `impl Owns` gives a type's `Value`, `decode` and `definition`. It says `agrees = { true }` if other
//! types may recur through it, and its crate then has that as a goal.
//!
//! An `impl Model` gives its `Value` and, under each variant's name, a function from the
//! fields' values. If every variant is recursive it also gives `any` value.
//!
//! An `impl Owns` may also say `is_elastic`. A member with a type and no value is a ghost parameter.
//!
//! A type with the bound `A: Allocator` on an `unsafe trait` keeps that bound's ghost members in its name, and
//! its `definition` sees them as `A-Allocator`. So each has to be a `Name`, a `Model` or a `Model → Model`.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

mod clones;
pub(crate) mod debugs;
mod defaults;
mod derived;
pub(crate) mod drops;
pub(crate) mod ends;
pub(crate) mod facts;
mod given;
mod held;
pub(crate) mod invariants;
pub(crate) mod kept;
mod markers;
mod ownership;
mod phantoms;
pub(crate) mod pins;
mod reading;
mod recursion;
mod rings;
pub(crate) mod rules;
pub(crate) mod stages;
pub(crate) mod unvarying;
mod values;

use crate::names::Library;
use crate::scope::implicit::is_bound_of;
use crate::scope::{Shape, Value};
use crate::stating::{Stated, Written};
use crate::terms::Terms;
use crate::traits::{Member, ghost_members};
use crate::{Error, Feature, Summaries};
use antt::Term;
use base::ItemId;
pub(crate) use clones::{clone_word, define_clone};
pub use clones::{cloned_contents, clones_by_copy, relates_fields};
pub(crate) use defaults::define_default;
pub use defaults::{DefaultSays, default_says, is_default_variant};
pub(crate) use derived::define_derived;
pub use derived::{
    constructors, deriving_module, discriminants, goes_by_fields, variants_in_order,
};
pub use facts::type_with_facts;
pub use held::described_in;
pub(crate) use held::early_values;
pub(crate) use markers::state_marker;
pub use markers::{bounded_arguments, copied_type, has_held_types, has_marker_law};
pub(crate) use phantoms::is_phantom;
pub use recursion::has_recursive_reader;
pub(crate) use recursion::note_recursion;
pub use rings::Ring;
use types::{
    DataRef, Definition, Head, HeadRef, ImplRef, ItemRef, KindRef, LangItem, Lifetime, Parameter,
    TypeRef,
};
pub(crate) use values::declared_part;
pub use values::{field_name, private_field_names};

/// Where a type's values and its ownership come from.
#[derive(Clone, Copy)]
enum Meaning<'w, 'a> {
    /// Its fields give both.
    Fields,
    /// It is an enum with no variants. Its only value is `tt`.
    Empty,
    /// Its fields give its ownership, and a value is its whole model.
    Unseen,
    /// An `impl Model` gives its values, with a ghost member for each variant.
    Model(&'w Written<'a>),
    /// An `impl Owns` gives both.
    Owns(&'w Written<'a>),
    /// The logic has both, under this name.
    BuiltIn(&'static str),
}

/// A type that is being stated.
#[derive(Drop)]
struct Data<'w, 'a> {
    written: &'w Written<'a>,
    ty: DataRef<'a>,
    definition: &'a Definition,
    meaning: Meaning<'w, 'a>,
    ring: Option<Ring<'a>>,
    /// The types whose readers are tied: that ring's, or those with a model in one that models cut.
    members: Vec<DataRef<'a>>,
    /// The rest of a cut one.
    between: Vec<DataRef<'a>>,
    terms: Terms<'a>,
}

/// `described_by` is the type's `impl Owns` or `impl Model`.
pub(crate) fn state_type<'a>(
    written: &Written<'a>,
    ty: DataRef<'a>,
    described_by: Option<&Written<'a>>,
    stated: &mut Stated,
) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    let (item, definition) = (written.item, ty.get());

    // These are scalars, or forms of type of their own.
    if matches!(
        item.lang(),
        Some(LangItem::MaybeNan | LangItem::MaybeUninit)
    ) {
        return Ok(());
    }

    if let Some(description) = described_by
        && let KindRef::Impl(it) = &description.item.kind()
        && !has_same_parameters(*it, item)
    {
        return Err(Error::DifferentParameters);
    }

    let meaning = match (built_in(item.lang()), described_by) {
        (Some(name), _) => Meaning::BuiltIn(name),
        (None, None) if definition.is_enum() && definition.variants().is_empty() => Meaning::Empty,
        (None, None) if written.summaries.is_unseen(ty.id()) => Meaning::Unseen,
        (None, None) => Meaning::Fields,
        (None, Some(description)) if definition.proof_view() == types::ProofView::Custom =>
            Meaning::Owns(description),
        (None, Some(description)) => Meaning::Model(description),
    };

    let is_in_a_ring = written.summaries.is_in_a_ring(ty.id());
    let ring = if is_in_a_ring { Ring::of(ty) } else { None };
    let (members, between) = rings::tied_and_between(ty, ring.is_some());
    let mut data = Data {
        written,
        ty,
        definition,
        meaning,
        ring,
        members,
        between,
        terms: Terms::new(item)?,
    };
    if data.members.len() > 1 {
        stated.tied.push(ty.id());
    }
    data.check_members()?;
    data.define_given(stated)?;
    data.define_values(stated)?;
    data.define_source(stated)?;
    data.define_kept(stated)?;
    data.define_facts(stated)?;
    if has_ownership(item) {
        data.define_ownership(stated)?;
        rules::define_rule(written, ty, stated)?;
    }
    Ok(())
}

/// Reads a type that a future holds. Its variables are those of the future's own reader.
pub fn reader_in_future<'a>(
    summaries: &'a Summaries,
    future: DataRef<'a>,
    held: TypeRef<'a>,
) -> Result<Term, Error> {
    let written = Written::unwritten(summaries, future.item());
    let mut data = with_fields(&written, future)?;
    let value = data.field_type(held)?;
    data.open_reader(&value)
}

fn with_fields<'w, 'a>(written: &'w Written<'a>, ty: DataRef<'a>) -> Result<Data<'w, 'a>, Error> {
    Ok(Data {
        written,
        ty,
        definition: ty.get(),
        meaning: Meaning::Fields,
        ring: None,
        members: Vec::new(),
        between: Vec::new(),
        terms: Terms::new(written.item)?,
    })
}

/// The type that this impl gives a meaning to, if it is an `impl Owns` or an `impl Model`.
pub fn described_type<'a>(implementation: ImplRef<'a>) -> Option<DataRef<'a>> {
    match &implementation.self_ty().head_ref() {
        HeadRef::Named(ty) if is_description(implementation) => Some(*ty),
        _ => None,
    }
}

/// The struct or enum that this is an impl of `Copy`, `Send` or `Sync` for.
pub fn marked_type<'a>(item: ItemRef<'a>) -> Option<DataRef<'a>> {
    let KindRef::Impl(it) = &item.kind() else {
        return None;
    };
    match (it.trait_of()?.item().lang()?, it.self_ty().head_ref()) {
        (LangItem::Copy | LangItem::Send | LangItem::Sync, HeadRef::Named(ty)) => Some(ty),
        _ => None,
    }
}

/// Whether this is an `impl Owns` or an `impl Model` for something other than a struct or an enum.
pub(crate) fn describes_nothing(implementation: ImplRef<'_>) -> bool {
    is_description(implementation) && described_type(implementation).is_none()
}

/// Whether this impl says something of what a linked type owns.
pub(crate) fn presumes_definition(implementation: ImplRef<'_>) -> bool {
    let lang = implementation.trait_of().and_then(|of| of.item().lang());
    matches!(implementation.self_ty().head_ref(), HeadRef::Named(ty) if ty.item().get().is_linked())
        && (is_description(implementation)
            || matches!(lang, Some(LangItem::Copy | LangItem::Drop | LangItem::Sync)))
}

pub(crate) fn is_description(implementation: ImplRef<'_>) -> bool {
    implementation.trait_of().is_some_and(
        |of| matches!(of.item().lang(), Some(LangItem::Owns | LangItem::Model)),
    )
}

/// An impl's ghost members are read in its type's scope, so the two have to name things alike.
fn has_same_parameters(description: ImplRef<'_>, ty: ItemRef<'_>) -> bool {
    let (self_type, own) = (description.self_ty(), description.item().generics());
    if own.levels().len() != ty.generics().levels().len() {
        return false;
    }
    for (index, (given, declared)) in own
        .levels()
        .iter()
        .zip(ty.generics().levels().iter())
        .enumerate()
    {
        let passed = self_type.levels().get(index).copied().flatten();
        if given.name().as_str() != declared.name().as_str()
            || passed.and_then(|it| it.as_declared()) != u32::try_from(index).ok()
        {
            return false;
        }
    }

    for (given, declared) in self_type
        .lifetimes()
        .iter()
        .zip(ty.generics().lifetimes().iter())
    {
        let Lifetime::Declared(index) = *given else {
            return false;
        };
        if !own
            .lifetimes()
            .get(index as usize)
            .is_some_and(|name| name.as_str() == declared.as_str())
        {
            return false;
        }
    }

    for (given, declared) in self_type.children().zip(ty.generics().parameters().iter()) {
        let Head::Parameter(index) = given.head() else {
            return false;
        };
        if let (
            Some(Parameter::Type(name) | Parameter::Const(name)),
            Parameter::Type(expected) | Parameter::Const(expected),
        ) = (own.parameters().get(index as usize), declared)
            && name.as_str() != expected.as_str()
        {
            return false;
        }
    }
    true
}

/// Whether a type defines its own ownership. The rest are the logic's scalars.
pub fn has_ownership(ty: ItemRef<'_>) -> bool {
    !ty.get().is_linked()
        && !matches!(
            ty.lang(),
            Some(LangItem::MaybeNan | LangItem::MaybeUninit | LangItem::NonNull)
        )
}

fn built_in(lang: Option<LangItem>) -> Option<&'static str> {
    match lang? {
        LangItem::NonNull => Some("non_null"),
        LangItem::RefSlice => Some("ref_slice"),
        LangItem::MutSlice => Some("mut_slice"),
        _ => None,
    }
}

/// The logic names these in its own way, since generated proofs open them.
fn is_dyn_pointer(lang: Option<LangItem>) -> bool {
    matches!(
        lang,
        Some(
            LangItem::Table
                | LangItem::RefDyn
                | LangItem::MutDyn
                | LangItem::PinDyn
                | LangItem::BoxDyn
                | LangItem::PinBoxDyn
        )
    )
}

impl<'w, 'a> Data<'w, 'a> {
    fn id(&self) -> ItemId {
        self.written.item.id()
    }

    /// One of its own public definitions.
    fn own(&self, part: &str) -> Term {
        Library::Contracts.cite(self.written.item, part)
    }

    /// Refuses a member of its `impl Owns` or `impl Model` that it doesn't know, or a type on one.
    /// A model's `any` is read only if the type recurs and has no variant to make a value from.
    fn check_members(&self) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        let (description, mut known) = match self.meaning {
            Meaning::Owns(it) => (
                it,
                vec![
                    "Value",
                    "decode",
                    "definition",
                    "agrees",
                    "facts",
                    "is_elastic",
                    "keeps_invariants",
                    "reads_ends",
                ],
            ),
            Meaning::Model(it) => (it, vec!["Value", "any", "facts", "reads_ends"]),
            _ => return Ok(()),
        };

        for variant in self.definition.variants() {
            check_order(description, variant)?;
        }

        let is_model = matches!(self.meaning, Meaning::Model(_));
        if is_model {
            for variant in self.definition.variants() {
                known.push(model_member(variant));
            }
        }

        for it in ghost_members(description.syntax) {
            let is_read = match (it.ty, it.value) {
                (None, Some(_)) => known.contains(&it.name),
                (Some(_), None) => !is_model && !known.contains(&it.name),
                (Some(_), Some(_)) => is_model && it.name == given::GIVEN,
                _ => false,
            };
            if !is_read {
                return Err(Error::UnknownGhostMember);
            }
            let is_a_flag = it.name == "agrees" || it.name == "keeps_invariants";
            if (!is_model && is_a_flag || it.name == "reads_ends")
                && it
                    .value
                    .is_some_and(|value| value.as_str().trim() != "true")
            {
                return Err(Error::ProofInSource);
            }
        }
        Ok(())
    }

    fn field_type(&mut self, ty: TypeRef<'a>) -> Result<Value<'a>, Error> {
        let own = self.terms.scope.own();
        self.terms.scope.evaluate(ty, &own)
    }

    /// A type and its parts, but for those behind a raw pointer, in a signature or in a phantom argument.
    fn held_types(&self, ty: &Value<'a>) -> Vec<Value<'a>> {
        let (mut held, mut pending) = (Vec::new(), vec![ty.clone()]);
        while let Some(next) = pending.pop() {
            held.push(next.clone());
            if !matches!(
                next.shape(),
                Shape::Built(Head::Pointer { .. } | Head::Function { .. } | Head::Dyn)
            ) {
                for (index, argument) in next.arguments().values.iter().enumerate() {
                    if !matches!(next.as_data(), Some(it) if is_phantom(it, index)) {
                        pending.push(argument.clone());
                    }
                }
            }
        }
        held
    }

    fn is_recursive(&self) -> bool {
        is_among(self.ty, &self.members) || is_recursive(self.ty)
    }

    /// Whether this is the type itself, at its own parameters.
    fn is_self(&self, ty: &Value<'a>) -> bool {
        ty.shape() == Shape::Built(Head::Named(self.id()))
            && ty.arguments().has_values_of(&self.terms.scope.own())
    }
}

/// An `impl Owns` or an `impl Model` takes a variant's fields by position, and the public ones come first.
fn check_order(description: &Written<'_>, variant: &types::Variant) -> Result<(), Error>
    panics_only_if { AnttMayPanic }
{
    let mut function = "";
    for it in ghost_members(description.syntax) {
        if let Some(value) = it.value
            && it.name == model_member(variant)
        {
            function = value.as_str();
        }
    }

    for (index, field) in variant.fields().iter().enumerate() {
        if field.position() as usize != index {
            return Err(Error::PrivateFieldFirst);
        }
        if antt::binds_elsewhere(function, field.name(), index) {
            return Err(Error::MisplacedField);
        }
    }
    Ok(())
}

/// `λ _ .. _. body`
pub(crate) fn ignoring(count: usize, mut body: Term) -> Term {
    for _ in 0..count {
        body = Term::lambda("_", body);
    }
    body
}

/// A ghost member of an `impl Owns` or an `impl Model`.
fn member(description: &Written<'_>, name: &str) -> Result<Term, Error> {
    Ok(description.snippet(text_of(description, name)?))
}

/// The same, for one that sees no const parameter.
fn member_over_types(description: &Written<'_>, name: &str) -> Result<Term, Error> {
    Ok(description.snippet_over_types(text_of(description, name)?))
}

fn text_of<'a>(description: &Written<'a>, name: &str) -> Result<syntax::Term<'a>, Error> {
    let mut found = Err(Error::MissingGhostMember);
    for Member {
        name: given,
        value,
        ..
    } in ghost_members(description.syntax) {
        if given == name {
            if found.is_ok() {
                return Err(Error::UnknownGhostMember);
            }
            found = value.ok_or(Error::MissingGhostMember);
        }
    }
    found
}

/// The member of an `impl Model` that has a variant's function. Three names are taken by other members.
pub(crate) fn model_member(variant: &types::Variant) -> &str {
    match variant.name() {
        "Value" => "make_Value",
        "any" => "make_any",
        "given" => "make_given",
        name => name,
    }
}

pub fn is_recursive(ty: DataRef<'_>) -> bool {
    is_among(ty, &types_held(ty))
}

/// The structs and enums that a type's fields mention.
fn types_in_fields<'a>(ty: DataRef<'a>) -> Vec<DataRef<'a>> {
    types_among(&heads_in_fields(ty))
}

/// The same, without those in a phantom argument.
fn types_held<'a>(ty: DataRef<'a>) -> Vec<DataRef<'a>> {
    types_among(&heads_in(ty, false))
}

fn types_among<'a>(heads: &[HeadRef<'a>]) -> Vec<DataRef<'a>> {
    let mut found = Vec::new();
    for head in heads {
        if let HeadRef::Named(other) = head
            && !is_among(*other, &found)
        {
            found.push(*other);
        }
    }
    found
}

pub(crate) fn is_among(ty: DataRef<'_>, types: &[DataRef<'_>]) -> bool {
    for other in types {
        if other.id() == ty.id() {
            return true;
        }
    }
    false
}

/// Whether its name has no argument, level or ghost.
pub fn has_plain_name(ty: DataRef<'_>) -> bool {
    let generics = ty.item().generics();
    generics.parameters().is_empty()
        && generics.lifetimes().is_empty()
        && generics.levels().is_empty()
        && !ty.takes_ghosts()
}

/// Leaves out what is behind a raw pointer or in a signature, which the type doesn't hold, and a
/// `dyn` that is `Send` or `Sync`.
fn heads_in_fields<'a>(ty: DataRef<'a>) -> Vec<HeadRef<'a>> {
    heads_in(ty, true)
}

fn heads_in<'a>(ty: DataRef<'a>, with_phantoms: bool) -> Vec<HeadRef<'a>> {
    let mut pending = Vec::new();
    for (_, mut fields) in ty.variants() {
        pending.append(&mut fields);
    }

    let (mut heads, mut impls) = (Vec::new(), Vec::new());
    while let Some(next) = pending.pop() {
        pending.append(&mut next.inner_types(&mut impls));
        if !is_for_any_thread(next) {
            heads.push(next.head_ref());
        }
        if !with_phantoms {
            pending.append(&mut phantoms::held_arguments(next));
        } else if !matches!(
            next.head(),
            Head::Pointer { .. } | Head::Function { .. } | Head::Dyn
        ) {
            for part in next.children() {
                pending.push(part);
            }
        }
    }
    heads
}

fn is_for_any_thread(ty: TypeRef<'_>) -> bool {
    ty.children().any(|bound| is_bound_of(bound, LangItem::Send)
        || is_bound_of(bound, LangItem::Sync))
}
