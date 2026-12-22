// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What MIR's type checker knows of each item.
//!
//! Nothing here is trusted, since the verdict checks that every crate used the same headers.

use crate::code::own_declaration;
use crate::error::ill_formed;
use crate::link::table;
use crate::{Contracts, Error};
use antt::{Module, Term};
use base::{IdVec, ItemId, Name};
use codegen::{Named, Unit};
use goals::{Declared, Library};
use known::{admit_item, view_of_crate};
use lower::{Context, Header, Kind, Signature};
use mir::{Declaration, Function, Impl, PackedDeclaration, ThreadLocal, TypeDefinition};
use quote::{cite, quote_generics, quote_id, quote_index, quote_ty, quote_types};
use statements::list;
use std::collections::{BTreeMap, BTreeSet};
use types::{Item, ItemKind, Items, LangItem, Tested};

/// A header that has a definition. Its name is its sort, like `impl`, and it has the items that it names.
pub type Defined = Named<IdVec<(), ItemId>>;

/// Defines the headers of these items, and of the built-in ones if this crate has them.
#[never_panics]
pub fn define_headers(
    generated: &mut Module,
    items: &Items,
    ids: &[ItemId],
) -> Result<Vec<Defined>, Vec<Error>> {
    let (tested, mut defined) = (&mut Tested::new(items), Vec::new());

    // An item that doesn't lower is an error of the crate's other steps.
    for id in ids {
        if !items.find(*id).is_some_and(may_have_header) {
            continue;
        }
        let mut marks = tested.marks();
        let declared = admit_item(tested, &mut marks, *id).ok_or_else(ill_formed)?;
        let described = declared.described().ok_or_else(ill_formed)?;
        if let Ok(Some(header)) = Context::typing_header(described) {
            defined.push(define_header(generated, *id, &header));
        }
    }
    let mut marks = tested.marks();
    if items
        .lang(LangItem::Drop)
        .is_some_and(|id| ids.contains(&id))
    {
        let view = view_of_crate(tested, &mut marks).ok_or_else(ill_formed)?;
        let library = view.built_ins().ok_or_else(ill_formed)?;
        if let Ok(built_in) = Context::built_in_headers(library) {
            for (id, header) in &built_in {
                defined.push(define_header(generated, *id, header));
            }
        }
    }
    Ok(defined)
}

/// Names the extra header of a linked type. That has the type's MIR, which the declaring crate's theorem lacks.
pub const LINKED: &str = "linked";

#[never_panics]
pub fn define_linked_header(generated: &mut Module, ty: &Declared) -> Defined {
    let header = typed("type_header")
        .apply(quote_id(ty.id()))
        .apply(ty.mir())
        .apply(Library::Headers.cite(ty.krate(), &header_name("type", ty.id())));
    let name = header_name(LINKED, ty.id());
    generated.define(&name, typed("ItemHeader"), header, None);
    Named::new(ty.id(), Name::new(LINKED), IdVec::new())
}

#[never_panics]
fn may_have_header(item: &Item) -> bool {
    !matches!(
        item.kind(),
        ItemKind::Alias(_) | ItemKind::Static(_) | ItemKind::ThreadLocal(_)
    )
}

/// The logic's `CrateHeaders` for this MIR and the traits in `own`, with no imports. Also returns the items
/// whose headers its check needs.
#[never_panics]
pub fn header_lists(krate: &str, mir: &Unit, own: &[Defined]) -> (Term, Vec<ItemId>) {
    let header = |sort: &str, id: ItemId| Library::Headers.cite(krate, &header_name(sort, id));

    let (mut types, mut impls, mut signatures, mut traits) = (
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let (mut named, mut checked) = (Vec::new(), BTreeSet::new());

    for it in mir.functions() {
        signatures.push(header("function", it.id()));
        goals::in_function(it.item().get(), &mut named);
        checked.insert(it.id());
    }
    for it in mir.declarations() {
        match it.item().get() {
            Declaration::Type(_) => types.push(header("type", it.id())),
            Declaration::Impl(implementation) => {
                impls.push(header("impl", it.id()));
                goals::in_impl(implementation, &mut named);
            }
            _ => {}
        }
        in_declaration(it.item().get(), &mut named);
        checked.insert(it.id());
    }
    for it in own {
        let is_trait = it.name().as_str() == "trait";
        if is_trait {
            traits.push(Term::pair(quote_id(it.id()), header("trait", it.id())));
        }
        if is_trait || checked.contains(&it.id()) {
            named.extend_from_slice(it.item().as_slice());
        }
    }

    let headers = record()
        .with("type_kinds", list(types))
        .with("impl_kinds", list(impls))
        .with("signatures", list(signatures))
        .with("traits", list(traits))
        .with("imported", list(Vec::new()));

    named.sort();
    named.dedup();
    (headers.into_record(), named)
}

/// In the order of their tags in the logic's `header_key`.
const SORTS: [&str; 6] = [
    "type",
    "impl",
    "function",
    "trait",
    "static",
    "thread_local",
];

#[never_panics]
pub fn header_table(krate: &str, contracts: &[Contracts], mir: &Unit, own: &[Defined]) -> Term {
    let mut lists = BTreeMap::new();
    for sort in SORTS.iter().copied() {
        for (id, declaration) in items_of_sort(mir, own, sort) {
            let mut header = typed(&format!("{sort}_header")).apply(quote_id(id));
            if sort != "static"
                && let Some(declaration) = declaration
            {
                header = header.apply(own_declaration(krate, contracts, declaration).mir());
            }
            if sort != "static" && sort != "thread_local" {
                header = header.apply(Library::Headers.cite(krate, &header_name(sort, id)));
            }
            let others = lists.remove(&id).unwrap_or(quote::nil());
            lists.insert(id, quote::cons(header, others));
        }
    }

    with_keys(table(lists.into_iter().collect()), mir, own)
}

/// The logic's `HeaderTable`.
#[never_panics]
pub fn with_keys(headers: Term, mir: &Unit, own: &[Defined]) -> Term {
    let mut keys = Vec::new();
    for (tag, sort) in SORTS.iter().copied().enumerate() {
        for (id, _) in items_of_sort(mir, own, sort) {
            keys.push(Term::WideNumber((tag as u128) << 64 | id.to_bits() as u128));
        }
    }

    record()
        .with("table", headers)
        .with("sorted_keys", list(keys))
        .into_record()
}

/// Each with its declaration, which a function or a trait doesn't have.
#[never_panics]
fn items_of_sort<'a>(
    mir: &'a Unit,
    own: &[Defined],
    sort: &str,
) -> BTreeMap<ItemId, Option<&'a Named<PackedDeclaration>>> {
    let mut items = BTreeMap::new();
    if sort == "function" {
        for it in mir.functions() {
            items.insert(it.id(), None);
        }
    } else if sort == "trait" {
        for it in own.iter().filter(|it| it.name().as_str() == sort) {
            items.insert(it.id(), None);
        }
    }

    for it in mir.declarations() {
        let declared = match it.item().get() {
            Declaration::Type(_) => "type",
            Declaration::Impl(_) => "impl",
            Declaration::Static(_) => "static",
            Declaration::ThreadLocal(_) => "thread_local",
        };
        if declared == sort {
            items.insert(it.id(), Some(it));
        }
    }
    items
}

/// An item of `RattleGuarantees.Typed`.
#[never_panics]
pub fn typed(name: &str) -> Term {
    cite("RattleGuarantees", "Typed", name)
}

/// What it takes to use a declaration, which for an impl leaves out its methods.
#[never_panics]
pub fn in_declaration(declaration: Declaration<'_>, named: &mut Vec<ItemId>) {
    match declaration {
        Declaration::Type(TypeDefinition { generics, .. }) => goals::in_generics(generics, named),
        Declaration::Static(it) => goals::in_static(it, named),
        Declaration::ThreadLocal(ThreadLocal { terms, .. }) => goals::in_terms(terms, named),
        Declaration::Impl(
            Impl {
                trait_id,
                generics,
                ..
            },
        ) => {
            named.push(trait_id);
            goals::in_generics(generics, named);
        }
    }
}

#[never_panics]
pub fn header_name(sort: &str, id: ItemId) -> String {
    format!("{sort}-header-{:016x}", id.to_bits())
}

#[never_panics]
fn define_header(generated: &mut Module, id: ItemId, header: &Header) -> Defined {
    let mut named = Vec::new();
    let kinds_type = || cite("std", "List", "List").apply(checker("Kind"));

    let (sort, ty, term) = match header {
        Header::Type(kinds) => ("type", kinds_type(), quote_kinds(kinds, &mut named)),
        Header::Impl(kinds) => ("impl", kinds_type(), quote_kinds(kinds, &mut named)),
        Header::Function(signature) => (
            "function",
            checker("Signature"),
            quote_signature(signature, &mut named),
        ),
        Header::Trait(parts, methods) => {
            let mut signatures = Vec::new();
            for method in methods {
                signatures.push(quote_signature(method, &mut named));
            }
            let fields = record()
                .with("generics", generics_of(parts, &mut named))
                .with("parts", quote_kinds(parts.kinds(), &mut named))
                .with("methods", list(signatures));
            ("trait", checker("Trait"), fields.into_record())
        }
    };

    generated.define(&header_name(sort, id), ty, term, None);
    Named::new(id, Name::new(sort), IdVec::from_vec(named))
}

/// For a function that has no item, and only scalars in its signature.
#[never_panics]
pub fn define_plain_header(
    generated: &mut Module,
    function: &Named<mir::PackedFunction>,
) -> Defined {
    let Function {
        generics,
        parameters,
        result: result_type,
        ..
    } = function.item().get();
    let scope = record()
        .with("generics", quote_generics(generics))
        .with("kinds", list(Vec::new()));
    let signature = record()
        .with("scope", scope.into_record())
        .with("parameters", quote_types(parameters))
        .with("result", quote_ty(result_type));

    let name = header_name("function", function.id());
    generated.define(&name, checker("Signature"), signature.into_record(), None);
    Named::new(function.id(), Name::new("function"), IdVec::new())
}

#[never_panics]
fn quote_signature(signature: &Signature, named: &mut Vec<ItemId>) -> Term {
    let scope = record()
        .with("generics", generics_of(signature, named))
        .with("kinds", quote_kinds(signature.kinds(), named));
    let Function {
        parameters,
        result: result_type,
        ..
    } = signature.function();
    record()
        .with("scope", scope.into_record())
        .with("parameters", quote_types(parameters))
        .with("result", quote_ty(result_type))
        .into_record()
}

#[never_panics]
fn generics_of(signature: &Signature, named: &mut Vec<ItemId>) -> Term {
    goals::in_function(signature.function(), named);
    let Function { generics, .. } = signature.function();
    quote_generics(generics)
}

#[never_panics]
pub fn quote_kinds(kinds: &[Kind], named: &mut Vec<ItemId>) -> Term {
    let mut quoted = Vec::new();
    for kind in kinds {
        quoted.push(match kind {
            Kind::Type => checker("a_type"),
            Kind::Constant => checker("a_constant"),
            Kind::AnyWitness => checker("any_witness"),
            Kind::Witness(trait_id, fixed) => {
                named.push(*trait_id);
                checker("a_witness")
                    .apply(quote_id(*trait_id))
                    .apply(quote_all_fixed(fixed))
            }
            Kind::Family(trait_id, count, fixed) => {
                named.push(*trait_id);
                checker("a_family")
                    .apply(quote_id(*trait_id))
                    .apply(quote_index(*count))
                    .apply(quote_all_fixed(fixed))
            }
        });
    }
    list(quoted)
}

#[never_panics]
fn quote_all_fixed(fixed: &[(Vec<u32>, u32)]) -> Term {
    list(
        fixed
            .iter()
            .map(|(path, term)| quote_fixed(path, *term))
            .collect(),
    )
}

#[never_panics]
fn quote_fixed(path: &[u32], term: u32) -> Term {
    record()
        .with(
            "path",
            list(path.iter().map(|part| quote_index(*part)).collect()),
        )
        .with("term", quote_index(term))
        .into_record()
}

#[never_panics]
fn record() -> statements::Named {
    statements::Named::new()
}

#[never_panics]
fn checker(name: &str) -> Term {
    cite("RattleTypeCheck", "Headers", name)
}
