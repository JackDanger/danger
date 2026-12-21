// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derived `Debug`'s `shows`, in the words of std's `specs/Derive.antt`.
//!
//! The method is proved to ensure it, but would also ensure anything weaker. So a clause that
//! cites it trusts this.

use crate::data::clones::relates_fields;
use crate::data::derived::cycles::may_cite;
use crate::data::derived::{Impls, constructors, deriving_module, find_only_impl, list_impls};
use crate::data::described_type;
use crate::data::values::field_name;
use crate::names::{Library, Named, apply_all, list};
use crate::scope::Value;
use crate::stating::{Located, Stated, Written};
use crate::summary::Wording;
use crate::terms::{Selection, Terms};
use crate::{Error, Feature, Summaries, Summary, if_stated};
use antt::Term;
use base::{ItemId, ItemPath, Name};
use std::collections::{BTreeMap, BTreeSet};
use types::{
    DataRef, Field, HeadRef, KindRef, ProofView, TraitImplRef, TraitRef, TypeRef, Variant,
};

const MARK: &str = "derived";

/// Whether an impl is a derived `Debug` that goes by its type's fields.
pub fn shows_fields(summaries: &Summaries, implementation: ItemId) -> bool {
    match summaries.find(implementation) {
        Some(it) => it.wordings.iter().any(|said| said.part.as_str() == MARK),
        None => false,
    }
}

/// Whether `#[derive(Debug)]` wrote it.
fn is_derived_debug(located: &Located<'_>) -> bool {
    if let KindRef::Impl(it) = &located.item.kind()
        && let Some(of) = it.trait_of()
    {
        return of.item().krate() == "std"
            && of.item().name() == "Debug"
            && crate::clauses::has_attribute(Some(located.syntax), MARK);
    }
    false
}

/// The methods of those impls, each with whether its type is marked `#[partial]`.
pub fn derived_debug_methods(all: &[Located<'_>]) -> BTreeMap<ItemId, bool> {
    let (mut partial, mut methods) = (BTreeSet::new(), BTreeMap::new());
    for located in all {
        if let KindRef::Type(_) = &located.item.kind()
            && crate::clauses::has_attribute(Some(located.syntax), "partial")
        {
            partial.insert(located.item.id());
        }
    }
    for located in all {
        if is_derived_debug(located)
            && let KindRef::Impl(it) = &located.item.kind()
        {
            let is_partial =
                matches!(it.self_ty().head_ref(), HeadRef::Named(ty) if partial.contains(&ty.id()));
            methods.insert(located.item.id().child("fmt"), is_partial);
        }
    }
    methods
}

/// Any other keeps its trait's defaults, or what `specs/Impls.antt` gives it.
pub(crate) fn note_shown(all: &[Located<'_>], summaries: &mut Summaries) {
    let mut described = BTreeSet::new();
    for located in all {
        if let KindRef::Impl(it) = &located.item.kind()
            && let Some(ty) = described_type(*it)
        {
            described.insert(ty.id());
        }
    }

    for located in all {
        if is_derived_debug(located)
            && let KindRef::Impl(it) = &located.item.kind()
            && let HeadRef::Named(ty) = it.self_ty().head_ref()
            && ty.get().proof_view() != ProofView::Custom
            && relates_fields(ty, described.contains(&ty.id()))
            && summaries.keeps_default(located.item.id(), "fmt_gives")
            && summaries.keeps_default(located.item.id(), "shows")
        {
            let mut summary = Summary::of_trait(Vec::new());
            summary.wordings.push(Wording::unparsed(MARK, ""));
            summaries.insert(located.item.id(), summary);
            if summaries.impls.is_empty() {
                summaries.impls = list_impls(located.item.items());
            }
        }
    }
}

#[derive(Drop)]
struct Showing<'w, 'a> {
    impls: &'w Impls,
    terms: Terms<'a>,
    of: TraitRef<'a>,
    module: ItemPath,
    ty: DataRef<'a>,
    /// The type, at the impl's parameters.
    whole: Value<'a>,
}

/// Defines `derived`.
pub(crate) fn define_debug<'a>(
    written: &Written<'a>,
    it: TraitImplRef<'a>,
    stated: &mut Stated,
) -> Result<(), Error> {
    let (of, mut terms) = (it.bound.of, Terms::new(written.item)?);
    let own = terms.scope.own();
    let whole = terms.scope.evaluate(it.bound.subject, &own)?;
    let ty = whole
        .as_data()
        .ok_or(Error::Unsupported(Feature::DeriveOnType))?;
    let mut showing = Showing {
        impls: &written.summaries.impls,
        terms,
        of,
        module: deriving_module(of),
        ty,
        whole,
    };

    let (mut cases, mut speaks, mut only) = (Named::new(), Vec::new(), None);
    for (variant, mut fields) in ty.variants_with_fields() {
        fields.sort_by_key(|it| it.0.position());
        let known = showing.text_of(variant, &fields)?;
        speaks.push(showing.word(if known.is_some() { "true" } else { "false" }));

        let mut text = known.unwrap_or(showing.word("unstated"));
        if ty.get().is_enum() && (ty.get().variants().len() > 1 || !fields.is_empty()) {
            for (field, _) in fields.iter().rev() {
                text = Term::lambda(&format!("this-field-{}", field.position()), text);
            }
            cases.push(variant.name(), text);
        } else {
            only = Some(Term::lambda("this-value", text));
        }
    }

    let text = match only {
        Some(text) => text,
        None => Term::Cases(constructors(ty), Box::new(cases.into_fields())),
    };
    let values = showing.terms.value_type(&showing.whole)?;
    let members = vec![
        showing.terms.value_type(&showing.whole)?,
        text,
        list(speaks),
    ];
    written.define(
        stated,
        Library::Contracts,
        "derived",
        showing.terms.bind(Selection::Plain, 0)?,
        showing.word("Derived").apply(values),
        apply_all(showing.word("derive"), members),
    );
    Ok(())
}

impl<'w, 'a> Showing<'w, 'a> {
    /// There is none if a field's impl is unknown, or leads back to this one.
    fn text_of(
        &mut self,
        variant: &'a Variant,
        fields: &[(&'a Field, TypeRef<'a>)],
    ) -> Result<Option<Term>, Error> {
        let name = shown_name(self.ty, variant);

        let (mut so_far, mut is_named) = (None, false);
        for (field, declared) in fields {
            let Some(shown) = self.shown(*field, *declared)? else {
                return Ok(None);
            };
            is_named = field_name(field).as_str() == field.name();
            let label = bytes(if is_named { bare(field.name()) } else { "" });
            so_far = Some(match so_far {
                None => apply_all(self.word("first_field"), vec![bytes(name), label, shown]),
                Some(earlier) => {
                    let next = apply_all(self.word("next_field"), vec![label, shown]);
                    apply_all(self.word("join"), vec![earlier, next])
                }
            });
        }

        Ok(Some(match so_far {
            None => self.word("just").apply(bytes(name)),
            Some(all) => {
                let is_named = self.word(if is_named { "true" } else { "false" });
                let closer = self.word("closer").apply(is_named);
                apply_all(self.word("join"), vec![all, closer])
            }
        }))
    }

    fn shown(&mut self, field: &Field, declared: TypeRef<'a>) -> Result<Option<Term>, Error> {
        let at = self.whole.arguments();
        let ty = self.terms.scope.evaluate(declared, &at)?;
        let found = find_only_impl(&mut self.terms.scope, self.of, &ty, self.impls);
        let Some(witness) = if_stated(found)? else {
            return Ok(None);
        };
        if may_cite(&mut self.terms.scope, &witness, self.ty)? {
            return Ok(None);
        }
        let Some(members) = if_stated(self.terms.members(&witness))? else {
            return Ok(None);
        };

        let value = if self.ty.get().is_enum() {
            variable(&format!("this-field-{}", field.position()))
        } else {
            Term::project(variable("this-value"), &field_name(field))
        };
        let text = Term::project(Term::project(members, "shows"), "text");
        Ok(Some(text.apply(value)))
    }

    fn word(&self, name: &str) -> Term {
        Term::global(&self.module, name)
    }
}

/// What a variant, or a struct, is shown as first.
pub fn shown_name<'a>(ty: DataRef<'a>, variant: &'a Variant) -> &'a str {
    bare(if ty.get().is_enum() {
        variant.name()
    } else {
        ty.item().name()
    })
}

fn bare(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

fn bytes(text: &str) -> Term {
    list(text.bytes().map(|it| Term::Number(it as u64)).collect())
}

fn variable(name: &str) -> Term {
    Term::Variable(Name::new(name))
}
