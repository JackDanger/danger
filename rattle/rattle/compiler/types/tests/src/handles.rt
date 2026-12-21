// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use expecting::{ExpectInInterner, new_item};
use types::{
    ClosedItems, Flaw, FullName, Generics, Head, Implementation, Inline, Interner, Item, ItemKind,
    Items, KindRef, LangItem, Owner, Parameter, Part, PartRef, Signature, Trait, TraitRef, Ty,
    Visibility,
};

fn id(name: &str) -> ItemId {
    ItemId::root("app").child(name)
}

/// A trait whose table has `Self`, its witness and then `head` over `Self`, and whose one part is the
/// type with this index.
fn trait_with(name: &str, lang: Option<LangItem>, head: Head, part: u32) -> Item {
    try_trait_with(name, lang, head, part).expect("the part is in the table")
}

fn try_trait_with(name: &str, lang: Option<LangItem>, head: Head, part: u32) -> Option<Item> {
    let mut table = Interner::new(2);
    table.intern(head, &[], &[Ty::from_index(0)]);
    let own = table.intern(bound(name), &[], &[Ty::from_index(0)]);

    let parts = vec![Part::Witness(Ty::from_index(part))];
    Item::try_new(
        FullName::root("app").child(name),
        Visibility::Public,
        lang,
        table.finish(),
        Generics::new(
            Vec::new(),
            vec![Parameter::Type(Name::new("Self")), Parameter::Witness(own)],
            Vec::new(),
            Vec::new(),
            0,
        ),
        ItemKind::Trait(Trait::new(false, false, parts, Vec::new(), Vec::new())),
    )
}

/// A trait `A` whose one method is `method`, which says that it is at this position.
fn trait_with_method(position: u32) -> [Item; 2] {
    let generics = |own, inherited| {
        let parameters = vec![Parameter::Type(Name::new("Self")), Parameter::Witness(own)];
        Generics::new(Vec::new(), parameters, Vec::new(), Vec::new(), inherited)
    };

    let mut table = Interner::new(2);
    let own = table.intern(bound("A"), &[], &[Ty::from_index(0)]);
    let methods = vec![id("method")];
    let declared = new_item(
        FullName::root("app").child("A"),
        Visibility::Public,
        None,
        table.finish(),
        generics(own, 0),
        ItemKind::Trait(Trait::new(false, false, Vec::new(), methods, Vec::new())),
    );

    let mut table = Interner::new(2);
    let own = table.intern(bound("A"), &[], &[Ty::from_index(0)]);
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let ty = table.intern(head, &[], &[Ty::from_index(0)]);
    let owner = Owner::Trait(id("A"), position);
    let written = Implementation::Written;
    let method = new_item(
        FullName::root("app").child("method"),
        Visibility::Public,
        None,
        table.finish(),
        generics(own, 2),
        ItemKind::Function(Signature::new(owner, None, ty, written, false, Inline::Unmarked)),
    );
    [declared, method]
}

fn bound(name: &str) -> Head {
    Head::Bound {
        trait_id: id(name),
        binds: 0,
        has_self: true,
    }
}

fn alias_of_pointer(children: usize) -> Item {
    let mut table = Interner::new(0);
    let never = table.intern(Head::Never, &[], &[]);
    let pointer = table.intern(
        Head::Pointer { is_mutable: false },
        &[],
        &vec![never; children],
    );
    new_item(
        FullName::root("app").child("A"),
        Visibility::Public,
        None,
        table.finish(),
        Generics::new(Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0),
        ItemKind::Alias(pointer),
    )
}

fn flaw_of(item: Item) -> Option<Flaw> {
    let mut items = Items::new();
    items.insert(item);
    ClosedItems::new(&items).err().map(|(_, flaw)| flaw)
}

fn supertrait<'a>(child: TraitRef<'a>) -> TraitRef<'a> {
    if let Some(PartRef::Witness(bound)) = child.parts().pop() {
        return bound.of;
    }
    panic!("the trait has a supertrait")
}

#[test]
fn handles_follow_a_cycle() {
    let mut items = Items::new();
    items.insert(trait_with("A", None, bound("B"), 2));
    items.insert(trait_with("B", None, bound("A"), 2));

    let closed = ClosedItems::new(&items).ok().expect("the items are closed");
    let Some(KindRef::Trait(first)) = closed.find(id("A")).map(|it| it.kind()) else {
        panic!("`A` is a trait");
    };
    assert_eq!(supertrait(first).item().name(), "B");
    assert_eq!(supertrait(supertrait(first)).item().name(), "A");
}

#[test]
fn a_missing_item_is_a_flaw() {
    assert_eq!(
        flaw_of(trait_with("A", None, bound("B"), 2)),
        Some(Flaw::Dangling)
    );
}

#[test]
fn an_item_of_another_kind_is_a_flaw() {
    let mut items = Items::new();
    items.insert(trait_with("A", None, Head::Named(id("A")), 2));
    assert!(items.close().is_err());
}

#[test]
fn a_witness_with_no_bound_is_a_flaw() {
    assert_eq!(
        flaw_of(trait_with("A", None, bound("A"), 0)),
        Some(Flaw::Dangling)
    );
}

#[test]
fn an_item_with_a_type_outside_its_table_is_refused() {
    assert!(try_trait_with("A", None, bound("A"), 2).is_some());
    assert!(try_trait_with("A", None, bound("A"), 3).is_none());
}

#[test]
fn a_lang_item_has_its_kind() {
    assert_eq!(
        flaw_of(trait_with("A", Some(LangItem::Copy), bound("A"), 2)),
        None
    );
    assert_eq!(
        flaw_of(trait_with("A", Some(LangItem::Option), bound("A"), 2)),
        Some(Flaw::WrongKind(LangItem::Option))
    );
}

#[test]
fn a_pointer_has_one_pointee() {
    assert_eq!(flaw_of(alias_of_pointer(1)), None);
    assert_eq!(flaw_of(alias_of_pointer(2)), Some(Flaw::IllKinded));
}

#[test]
fn a_method_names_its_position_also_after_a_first_closing() {
    let mut items = Items::new();
    for item in trait_with_method(0) {
        items.insert(item);
    }
    let (_, earlier) = ClosedItems::first(&items)
        .ok()
        .expect("the items are closed");
    assert!(ClosedItems::again(&items, &earlier).is_ok());

    let [_, moved] = trait_with_method(1);
    items.insert(moved);
    let flaw = ClosedItems::again(&items, &earlier).err();
    assert_eq!(flaw, Some((id("A"), Flaw::IllKinded)));
}

#[test]
fn items_stay_closed_only_if_a_replacement_has_no_flaw() {
    let mut items = Items::new();
    items.insert(trait_with("A", None, bound("A"), 2));
    assert!(items.close().is_ok());

    items.insert(trait_with("A", None, bound("A"), 2));
    assert!(items.is_closed());
    items.insert(trait_with("A", None, bound("B"), 2));
    assert!(!items.is_closed());
}

#[test]
fn closing_again_notices_that_a_mentioned_item_is_gone() {
    let mut items = Items::new();
    items.insert(trait_with("A", None, bound("A"), 2));
    items.insert(trait_with("B", None, bound("A"), 2));
    assert!(items.close().is_ok());

    items.remove(id("A"));
    assert!(items.close().is_err());
    items.insert(trait_with("A", None, bound("B"), 2));
    assert!(items.close().is_ok());
}
