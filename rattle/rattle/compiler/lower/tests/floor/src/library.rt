// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The few items that the bodies name.

use base::{ItemId, Name};
use expecting::{ExpectInInterner, new_item};
use types::{
    Definition, DropUse, FAMILY_TYPE, Field, Form, FullName, Generics, Head, Impl, Implementation,
    Inline, Interner, ItemKind, Items, LangItem, Origin, Owner, Parameter, Part, ProofView, Scalar,
    Signature, Trait, Ty, Variance, Variant, Visibility,
};

pub fn id(name: &str) -> ItemId {
    ItemId::root("core").child(name)
}

pub fn no_generics() -> Generics {
    Generics::new(Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0)
}

/// A generic parameter.
#[derive(Clone, Copy)]
enum Asks {
    Type,
    /// That the parameter with this index has the trait.
    Witness(&'static str, u32),
    /// That the first parameter can be called with the second.
    Callable,
}

/// An item's generics, and the table that has their bounds.
#[derive(Drop)]
struct Scope {
    types: Interner,
    generics: Generics,
}

fn scope(lifetime_count: usize, asked: &[Asks], inherited: u32) -> Scope {
    let mut types = Interner::new(narrow(asked.len()));
    let mut parameters = Vec::new();
    for it in asked {
        parameters.push(match *it {
            Asks::Type => Parameter::Type(Name::new("T")),
            Asks::Witness(name, subject) => {
                Parameter::Witness(bound(&mut types, name, Ty::from_index(subject)))
            }
            Asks::Callable => Parameter::Witness(callable(&mut types)),
        });
    }
    let lifetimes = vec![Name::new("a"); lifetime_count];
    let generics = Generics::new(lifetimes, parameters, Vec::new(), Vec::new(), inherited);
    Scope { types, generics }
}

fn narrow(count: usize) -> u32 {
    u32::try_from(count).expect("there are few")
}

fn bound(types: &mut Interner, name: &str, subject: Ty) -> Ty {
    let head = Head::Bound {
        trait_id: id(name),
        binds: 0,
        has_self: true,
    };
    types.intern(head, &[], &[subject])
}

fn callable(types: &mut Interner) -> Ty {
    let head = Head::Bound {
        trait_id: id("Fn"),
        binds: 0,
        has_self: true,
    };
    types.intern(head, &[], &[0, 1].map(Ty::from_index))
}

fn add(items: &mut Items, path: FullName, lang: Option<LangItem>, scope: Scope, kind: ItemKind) {
    let Scope { types, generics } = scope;
    items.insert(new_item(
        path,
        Visibility::Public,
        lang,
        types.finish(),
        generics,
        kind,
    ));
}

/// Only the number of its operands is read, so every type in it is `()`.
fn signature(scope: &mut Scope, owner: Owner, operands: usize, how: Implementation) -> ItemKind {
    let unit = scope.types.intern(Head::Scalar(Scalar::Unit), &[], &[]);
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let children = vec![unit; operands.saturating_add(1)];
    let ty = scope.types.intern(head, &[], &children);
    ItemKind::Function(Signature::new(owner, None, ty, how, false, Inline::Unmarked))
}

fn add_function(
    items: &mut Items,
    name: &str,
    lang: Option<LangItem>,
    asked: &[Asks],
    operands: usize,
    how: Implementation,
) {
    let mut scope = scope(0, asked, 0);
    let kind = signature(&mut scope, Owner::Module, operands, how);
    add(items, FullName::root("core").child(name), lang, scope, kind);
}

fn add_type(
    items: &mut Items,
    name: &str,
    lang: Option<LangItem>,
    scope: Scope,
    variants: Vec<Variant>,
) {
    let generics = &scope.generics;
    let count = generics
        .lifetimes()
        .len()
        .saturating_add(generics.parameters().len());
    let definition = Definition::new(
        Origin::Written,
        ProofView::Plain,
        variants.len() != 1,
        false,
        None,
        vec![Variance::Covariant; count],
        vec![DropUse::Uses; count],
        variants,
    );
    let path = FullName::root("core").child(name);
    add(items, path, lang, scope, ItemKind::Type(definition));
}

/// With fields that no body names.
fn opaque() -> Vec<Variant> {
    vec![Variant::new(
        Name::new("It"),
        Form::Braces,
        Vec::new(),
        true
    )]
}

/// The second holds a value of the first parameter.
fn nothing_or_one(nothing: &str, one: &str) -> Vec<Variant> {
    let field = Field::new(
        Name::new("0"),
        0,
        Visibility::Public,
        false,
        Ty::from_index(0),
    );
    vec![
        Variant::new(Name::new(nothing), Form::Unit, Vec::new(), false),
        Variant::new(Name::new(one), Form::Tuple, vec![field], false),
    ]
}

/// Each method comes with the number of its operands.
fn add_trait(
    items: &mut Items,
    name: &'static str,
    lang: Option<LangItem>,
    methods: &[(&str, usize)],
) {
    let asked = [Asks::Type, Asks::Witness(name, 0)];
    add_trait_over(items, name, lang, &asked, methods);
}

fn add_trait_over(
    items: &mut Items,
    name: &str,
    lang: Option<LangItem>,
    asked: &[Asks],
    methods: &[(&str, usize)],
) {
    let path = FullName::root("core").child(name);
    let mut ids = Vec::new();
    for &(method, operands) in methods {
        let (mut scope, owner) = (
            scope(0, asked, narrow(asked.len())),
            Owner::Trait(path.id(), narrow(ids.len())),
        );
        let kind = signature(&mut scope, owner, operands, Implementation::Required);
        add(items, path.child(method), None, scope, kind);
        ids.push(path.id().child(method));
    }
    let parts = vec![Part::Type(Name::new("Self"))];
    let it = Trait::new(methods.is_empty(), false, parts, ids, Vec::new());
    add(items, path, lang, scope(0, asked, 0), ItemKind::Trait(it));
}

/// The generics of a family of `Lend`: the trait's, then `T: Copy`, and then its own witness.
fn family_scope(family: ItemId) -> Scope {
    let mut types = Interner::new(5);
    let head = Head::Bound {
        trait_id: family,
        binds: 0,
        has_self: true,
    };
    let earlier = [0, 1, 2, 3].map(Ty::from_index);
    let parameters = vec![
        Parameter::Type(Name::new("Self")),
        Parameter::Witness(bound(&mut types, "Lend", Ty::from_index(0))),
        Parameter::Type(Name::new("T")),
        Parameter::Witness(bound(&mut types, "Copy", Ty::from_index(2))),
        Parameter::Witness(types.intern(head, &[], &earlier)),
    ];
    let generics = Generics::new(Vec::new(), parameters, Vec::new(), Vec::new(), 2);
    Scope { types, generics }
}

/// `trait Lend { type Of<T: Copy>: Shape + Copy + Drop + Future; }`
fn add_families(items: &mut Items) {
    let path = FullName::root("core").child("Lend");
    let (of, bounds) = (path.child("Of"), path.child("Of-bounds"));

    let parts = vec![
        Part::Type(Name::new("Self")),
        Part::Family(of.id()),
        Part::Family(bounds.id()),
    ];
    let it = Trait::new(false, false, parts, Vec::new(), Vec::new());
    let outer = scope(0, &[Asks::Type, Asks::Witness("Lend", 0)], 0);
    add(items, path, None, outer, ItemKind::Trait(it));

    let parts = vec![Part::Type(Name::new("Self")), Part::Type(Name::new("Of"))];
    let it = Trait::new(false, false, parts, Vec::new(), Vec::new());
    let inner = family_scope(of.id());
    add(items, of, None, inner, ItemKind::Trait(it));

    let mut inner = family_scope(bounds.id());
    let arguments = [1, 2, 3].map(Ty::from_index);
    let applied = inner.types.intern(Head::Apply(1), &[], &arguments);
    let subject = inner.types.intern(Head::Part(FAMILY_TYPE), &[], &[applied]);
    let mut parts = vec![Part::Type(Name::new("Self"))];
    for name in ["Shape", "Copy", "Drop", "Future"] {
        parts.push(Part::Witness(bound(&mut inner.types, name, subject)));
    }
    let it = Trait::new(false, false, parts, Vec::new(), Vec::new());
    add(items, bounds, None, inner, ItemKind::Trait(it));
}

/// Each member takes only `self`.
fn add_impl(items: &mut Items, name: &str, of: &str, on: &str, members: &[&str]) {
    let path = FullName::root("core").child(name);
    let mut ids = Vec::new();
    for member in members {
        let (mut scope, owner) = (scope(0, &[], 0), Owner::Impl(path.id()));
        let kind = signature(&mut scope, owner, 1, Implementation::Written);
        add(items, path.child(member), None, scope, kind);
        ids.push(path.id().child(member));
    }
    let mut scope = scope(0, &[], 0);
    let own = scope.types.intern(Head::Named(id(on)), &[], &[]);
    let header = bound(&mut scope.types, of, own);
    let it = Impl::new(own, Some(header), ids, Origin::Written);
    add(items, path, None, scope, ItemKind::Impl(it));
}

fn add_traits(items: &mut Items) {
    add_trait(items, "Drop", Some(LangItem::Drop), &[("drop", 1)]);
    let methods = [("poll", 2), ("finish", 1)];
    add_trait(items, "Future", Some(LangItem::Future), &methods);
    add_trait(items, "Copy", Some(LangItem::Copy), &[]);
    let asked = [Asks::Type, Asks::Type, Asks::Callable];
    add_trait_over(items, "Fn", Some(LangItem::Fn), &asked, &[("call", 2)]);
    let methods = [("area", 1), ("scaled", 2), ("sides", 1)];
    add_trait(items, "Shape", None, &methods);
    add_families(items);
}

fn add_types(items: &mut Items) {
    let (one, two) = ([Asks::Type], [Asks::Type, Asks::Type]);
    add_type(items, "Loud", None, scope(0, &[], 0), opaque());
    for (name, lang, scope) in [
        ("RefSlice", LangItem::RefSlice, scope(1, &one, 0)),
        ("BoxDyn", LangItem::BoxDyn, scope(0, &one, 0)),
        ("NonNull", LangItem::NonNull, scope(0, &one, 0)),
        ("Table", LangItem::Table, scope(0, &two, 0)),
    ] {
        add_type(items, name, Some(lang), scope, opaque());
    }
    let variants = nothing_or_one("None", "Some");
    add_type(items, "Option", None, scope(0, &one, 0), variants);
    let variants = nothing_or_one("Pending", "Ready");
    add_type(items, "Poll", None, scope(0, &one, 0), variants);

    let asked = [
        Asks::Type,
        Asks::Type,
        Asks::Witness("Drop", 0),
        Asks::Witness("Future", 1),
    ];
    add_type(items, "Frame", None, scope(0, &asked, 0), opaque());

    let asked = [
        Asks::Type,
        Asks::Type,
        Asks::Witness("Lend", 0),
        Asks::Witness("Copy", 1),
    ];
    add_type(items, "LendFrame", None, scope(0, &asked, 0), opaque());
}

fn add_intrinsics(items: &mut Items) {
    let (one, two) = ([Asks::Type], [Asks::Type, Asks::Type]);
    let copied = [Asks::Type, Asks::Witness("Copy", 0)];
    let dropped = [Asks::Type, Asks::Witness("Drop", 0)];
    let shaped = [Asks::Type, Asks::Witness("Shape", 0)];
    let intrinsics: [(&str, &[Asks], usize); 12] = [
        ("store", &copied, 2),
        ("drop_in_place", &dropped, 1),
        ("swap_seq_cst", &one, 2),
        ("bit_cast", &two, 1),
        ("table_of", &shaped, 0),
        ("is_same", &[], 2),
        ("mul_add", &one, 3),
        ("truncating_cast", &two, 1),
        ("offset", &one, 2),
        ("distance", &one, 2),
        ("spin_loop", &[], 0),
        ("fence", &[], 0),
    ];
    for (name, asked, operands) in intrinsics {
        let how = Implementation::Intrinsic(Name::new(name));
        add_function(items, name, None, asked, operands, how);
    }
}

pub fn items() -> Items {
    let mut items = Items::new();
    add_traits(&mut items);
    add_types(&mut items);
    add_impl(&mut items, "LoudDrop", "Drop", "Loud", &["drop"]);
    add_impl(&mut items, "LoudShape", "Shape", "Loud", &["sides"]);
    add_impl(&mut items, "LoudCopy", "Copy", "Loud", &[]);
    add_intrinsics(&mut items);

    let (lang, how) = (Some(LangItem::DynFree), Implementation::Written);
    add_function(&mut items, "free_dyn", lang, &[], 2, how);
    let how = Implementation::SystemCall(Name::new("write"));
    add_function(&mut items, "write", None, &[], 2, how);
    let asked = [
        Asks::Type,
        Asks::Witness("Copy", 0),
        Asks::Witness("Drop", 0),
        Asks::Witness("Drop", 4),
        Asks::Type,
    ];
    add_function(
        &mut items,
        "consume",
        None,
        &asked,
        2,
        Implementation::Written,
    );

    let mut scope = scope(0, &[], 0);
    let mut kind = signature(&mut scope, Owner::Module, 0, Implementation::Written);
    if let ItemKind::Function(it) = &mut kind {
        it.make_extern_c(None);
    }
    let path = FullName::root("core").child("exported");
    add(&mut items, path, None, scope, kind);

    assert!(items.close().is_ok(), "each item that is named is here");
    items
}
