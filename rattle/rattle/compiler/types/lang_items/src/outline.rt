// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A declaration without the names that don't matter.
//!
//! Parameters are numbered, as `T1` and `'0`, and a trait's `Self` is `T0`. Another lang item goes by the
//! name in its attribute, and most other types are `_`.

use types::{
    Access, DataRef, FunctionRef, Head, HeadRef, IntTy, ItemRef, KindRef, Lifetime, OwnerRef,
    ParameterRef, PartRef, Scalar, ShapeRef, TraitRef, TypeRef,
};

pub fn of(item: ItemRef<'_>) -> String {
    match &item.kind() {
        KindRef::Type(it) => format!("type{} = {}", generics(item, 0), variants(*it)),
        KindRef::Trait(it) => format!("trait{} {{{} }}", generics(item, 1), members(*it)),
        KindRef::Function(it) => function(*it, ""),
        KindRef::Impl(it) => {
            let header = it.implements().unwrap_or(it.self_ty());
            format!("impl{} {}", generics(item, 0), ty(header))
        }
        _ => String::from("_"),
    }
}

fn variants(data: DataRef<'_>) -> String {
    let mut all = Vec::new();
    for (variant, typed) in data.variants_with_fields() {
        let mut fields = Vec::new();
        for (field, declared) in typed {
            let is_public = field.is_public() && !data.get().is_enum();
            fields.push(format!(
                "{}{}",
                if is_public { "pub " } else { "" },
                ty(declared)
            ));
        }

        let name = if data.get().is_enum() {
            variant.name()
        } else {
            ""
        };
        all.push(format!("{name}({})", with_commas(&fields)));
    }
    with_commas(&all)
}

/// Its final methods don't count.
fn members(declared: TraitRef<'_>) -> String {
    let mut all = Vec::new();
    for part in declared.parts().iter().skip(1) {
        all.push(match part {
            PartRef::Type(name) => format!("type {name}"),
            PartRef::Witness(bound) => ty(bound.ty),
            PartRef::Family(_) => String::from("type _<_>"),
        });
    }
    for method in declared.methods() {
        let signature = function(method, &format!(" {}", method.item().name()));
        let body = if method.get().has_body() {
            " { _ }"
        } else {
            ""
        };
        all.push(format!("{signature}{body}"));
    }
    for _ in declared.get().constants() {
        all.push(String::from("const"));
    }

    let mut text = String::new();
    for member in &all {
        text.push_str(&format!(" {member};"));
    }
    text
}

fn function(it: FunctionRef<'_>, name: &str) -> String {
    let inherited = match &it.owner() {
        OwnerRef::Trait(owner, _) => owner.item().generics().parameters().len(),
        _ => 0,
    };

    let mut text = String::new();
    if it.get().is_async() {
        text.push_str("async ");
    }
    if matches!(
        it.ty().head(),
        Head::Function {
            is_unsafe: true,
            ..
        }
    ) {
        text.push_str("unsafe ");
    }
    text.push_str(&format!("fn{name}{}(", generics(it.item(), inherited)));
    if it.get().receiver().is_some() {
        text.push_str("self: ");
    }

    let mut parameters = Vec::new();
    for parameter in it.signature().parameters() {
        parameters.push(ty(parameter));
    }
    format!(
        "{text}{}) -> {}",
        with_commas(&parameters),
        ty(it.signature().output)
    )
}

/// Its lifetimes, and then its parameters and bounds after the first `skipped`.
fn generics(item: ItemRef<'_>, skipped: usize) -> String {
    let parameters = match &item.kind() {
        KindRef::Trait(it) => it.split_parameters().0,
        _ => item.parameters(),
    };

    let mut all = Vec::new();
    for index in 0..item.generics().lifetimes().len() {
        all.push(format!("'{index}"));
    }
    for (index, parameter) in parameters.iter().enumerate().skip(skipped) {
        all.push(match parameter {
            ParameterRef::Type(_) => format!("T{index}"),
            ParameterRef::Const(_) => format!("const T{index}"),
            ParameterRef::Witness(bound) => ty(bound.ty),
        });
    }

    if all.is_empty() {
        return String::new();
    }
    format!("<{}>", with_commas(&all))
}

fn with_commas(all: &[String]) -> String {
    let mut text = String::new();
    for it in all {
        if !text.is_empty() {
            text.push_str(", ");
        }
        text.push_str(it);
    }
    text
}

/// A type, or a bound, whose first argument is its subject.
fn ty(whole: TypeRef<'_>) -> String {
    // Each is some text, and the type that follows it.
    let (mut text, mut pending) = (String::new(), vec![("", Some(whole))]);
    while let Some((before, next)) = pending.pop() {
        text.push_str(before);
        let Some(next) = next else {
            continue;
        };

        let (start, end) = brackets(next);
        text.push_str(&start);
        let Some(end) = end else {
            continue;
        };

        pending.push((end, None));
        let mut parts: Vec<TypeRef<'_>> = next.children().collect();
        while let Some(part) = parts.pop() {
            pending.push((if parts.is_empty() { "" } else { ", " }, Some(part)));
        }
    }
    text
}

/// What comes before its children, and what comes after them if they are shown.
fn brackets(it: TypeRef<'_>) -> (String, Option<&'static str>) {
    match &it.head_ref() {
        HeadRef::Named(data) if data.get().is_enum() && data.item().lang().is_none() => {
            (cases(*data), None)
        }
        HeadRef::Named(data) => named(data.item(), it),
        HeadRef::Bound { of, .. } => named(of.item(), it),
        HeadRef::Plain(Head::Parameter(index)) => (format!("T{index}"), None),
        HeadRef::Plain(Head::Scalar(Scalar::Unit)) => (String::from("()"), None),
        HeadRef::Plain(Head::Never) => (String::from("!"), None),
        HeadRef::Plain(Head::Scalar(Scalar::Bool)) => (String::from("bool"), None),
        HeadRef::Plain(Head::Scalar(Scalar::Int(IntTy::U8))) => (String::from("u8"), None),
        HeadRef::Plain(Head::Scalar(Scalar::Int(IntTy::U64))) => (String::from("u64"), None),
        HeadRef::Plain(Head::Scalar(Scalar::Int(IntTy::U128))) => (String::from("u128"), None),
        HeadRef::Plain(Head::Scalar(Scalar::Int(IntTy::Usize))) => (String::from("usize"), None),
        HeadRef::Plain(Head::Reference(access)) => (
            format!("&{} {}", lifetimes(it), keyword(*access)),
            Some(""),
        ),
        HeadRef::Plain(Head::Array) => (String::from("["), Some("]")),
        HeadRef::Plain(Head::Binding(_)) => (String::from("= "), Some("")),
        _ => (associated_type(it).unwrap_or(String::from("_")), None),
    }
}

/// For an enum that is no lang item, as `Ordering` isn't.
fn cases(data: DataRef<'_>) -> String {
    let mut all = Vec::new();
    for variant in data.get().variants() {
        let fields = if variant.fields().is_empty() {
            ""
        } else {
            "(_)"
        };
        all.push(format!("{}{fields}", variant.name()));
    }
    format!("enum {{ {} }}", with_commas(&all))
}

fn named(item: ItemRef<'_>, it: TypeRef<'_>) -> (String, Option<&'static str>) {
    let Some(lang) = item.lang() else {
        return (String::from("_"), None);
    };
    match (it.lifetimes().len(), it.children().len()) {
        (0, 0) => (String::from(lang.name()), None),
        (0, _) | (_, 0) => (format!("{}<{}", lang.name(), lifetimes(it)), Some(">")),
        _ => (format!("{}<{}, ", lang.name(), lifetimes(it)), Some(">")),
    }
}

fn lifetimes(it: TypeRef<'_>) -> String {
    let mut all = Vec::new();
    for lifetime in it.lifetimes() {
        all.push(match lifetime {
            Lifetime::Declared(index) => format!("'{index}"),
            _ => String::from("'_"),
        });
    }
    with_commas(&all)
}

fn keyword(access: Access) -> &'static str {
    match access {
        Access::Shared => "",
        Access::Unique => "mut ",
        Access::Pinned => "pin mut ",
        Access::Owning => "own ",
        Access::OwningPinned => "pin own ",
    }
}

/// As `T0::Output`, if it is of one of the item's bounds, or of a supertrait of one.
fn associated_type(it: TypeRef<'_>) -> Option<String> {
    let (mut path, mut root) = (Vec::new(), it);
    while let ShapeRef::Part(index, witness) = &root.shape() {
        path.push(*index as usize);
        root = *witness;
    }

    let Head::Parameter(index) = root.head() else {
        return None;
    };
    let parameters = it.item().parameters();
    let ParameterRef::Witness(bound) = parameters.get(index as usize)? else {
        return None;
    };
    let Head::Parameter(subject) = bound.subject.head() else {
        return None;
    };
    Some(format!("T{subject}::{}", name_at(bound.of, path)?))
}

/// The path has the first part last.
fn name_at(first: TraitRef<'_>, mut path: Vec<usize>) -> Option<String> {
    let mut of = first;
    loop {
        let parts = of.parts();
        match parts.get(path.pop()?)? {
            PartRef::Type(name) => return Some(String::from(*name)),
            PartRef::Witness(bound) if bound.subject.head() == Head::Parameter(0) => of = bound.of,
            _ => return None,
        }
    }
}
