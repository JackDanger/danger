// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which error is reported.

use crate::programs::{
    declare, define, jumps_to, link_on, object_of, points_into, returns, symbol,
};
use base::{ItemId, Name};
use link::Error;
use object::{
    Code, Contents, Data, Declaration, Definition, Field, Object, Pointer, Relocation, Runtime,
    Symbol,
};
use pool::Pool;

fn assert_fails(objects: Vec<Object>, expected: Error) {
    let error = link_on(4, objects).err().expect("the link fails");
    assert_eq!(format!("{error:?}"), format!("{expected:?}"));
}

fn defining(name: &str, contents: Contents) -> Object {
    object_of(vec![define(name, contents)])
}

fn importing(import: Declaration) -> Object {
    Object::new(Vec::new(), vec![import])
}

/// An item named `twin` whose hash is that of `f`.
fn twin() -> Declaration {
    Declaration::new(symbol("f"), Name::new("twin"), b"current".to_vec())
}

#[test]
fn an_item_is_defined_twice() {
    let objects = vec![defining("f", returns()), defining("f", returns())];
    assert_fails(objects, Error::Duplicate(Name::new("f")));
}

#[test]
fn two_items_share_a_hash() {
    let objects = vec![
        defining("f", returns()),
        object_of(vec![Definition::new(twin(), returns())]),
    ];
    assert_fails(objects, Error::Collision(Name::new("f"), Name::new("twin")));
}

#[test]
fn an_import_shares_only_a_hash() {
    let objects = vec![defining("f", returns()), importing(twin())];
    assert_fails(objects, Error::Undefined(Name::new("twin")));
}

#[test]
fn an_import_is_stale_though_no_code_refers_to_it() {
    let stale = Declaration::new(symbol("Square"), Name::new("Square"), b"earlier".to_vec());
    let objects = vec![defining("Square", Contents::Zeroed(0, 1)), importing(stale)];
    assert_fails(objects, Error::Stale(Name::new("Square")));
}

#[test]
fn the_first_missing_import_is_reported() {
    let objects = vec![importing(declare("first")), importing(declare("second"))];
    assert_fails(objects, Error::Undefined(Name::new("first")));
}

#[test]
fn a_target_is_defined_but_not_imported() {
    let objects = vec![
        defining("f", returns()),
        defining("table", points_into(symbol("f"))),
    ];
    assert_fails(
        objects,
        Error::UnknownTarget(Name::new("table"), symbol("f")),
    );
}

#[test]
fn the_runtime_lacks_a_routine() {
    let spawn = Symbol::Runtime(Runtime::Spawn);
    assert_fails(
        vec![defining("f", jumps_to(Symbol::Runtime(Runtime::Spawn)))],
        Error::UnknownTarget(Name::new("f"), spawn),
    );
}

fn with_input_bounds() -> Object {
    let bounds = Symbol::Static(ItemId::input_bounds());
    let declaration = Declaration::new(bounds, Name::new("bounds"), Vec::new());
    object_of(vec![Definition::new(declaration, Contents::Zeroed(24, 8))])
}

#[test]
fn the_input_bounds_need_one_definition_and_no_import() {
    let user = || defining("table", points_into(Symbol::Static(ItemId::input_bounds())));
    assert!(link_on(1, vec![user()]).is_err());
    assert!(link_on(1, vec![user(), with_input_bounds()]).is_ok());
    assert!(link_on(1, vec![user(), with_input_bounds(), with_input_bounds()]).is_err());
}

#[test]
fn the_inputs_can_be_neither_defined_nor_named() {
    assert_is_from_linux(ItemId::input_bytes());
    assert_is_from_linux(ItemId::input_pointers());
}

fn assert_is_from_linux(id: ItemId) {
    let bytes = Symbol::Static(id);
    let declaration = Declaration::new(bytes, Name::new("bytes"), Vec::new());
    let definition = Definition::new(declaration.clone(), Contents::Zeroed(8, 8));
    assert_fails(
        vec![object_of(vec![definition])],
        Error::Malformed(Name::new("bytes")),
    );

    let user = defining("table", points_into(bytes));
    assert!(link_on(1, vec![user]).is_err());
    assert!(link_on(1, vec![Object::new(Vec::new(), vec![declaration])]).is_err());
}

#[test]
fn a_pointer_lies_outside_its_static() {
    let value = Data::new(vec![0; 4], vec![Pointer::new(0, symbol("short"), 0)], 4);
    assert_fails(
        vec![defining("short", Contents::Variable(value))],
        Error::Malformed(Name::new("short")),
    );
}

#[test]
fn a_static_is_laid_out_as_a_thread_local() {
    let objects = vec![defining("shared", Contents::ThreadLocal(8, 8))];
    assert_fails(objects, Error::Malformed(Name::new("shared")));
}

#[test]
fn an_alignment_is_not_a_power_of_two() {
    for align in [0, 24, 3 << 12, u64::MAX] {
        let objects = vec![defining("odd", Contents::Zeroed(8, align))];
        assert_fails(objects, Error::BadAlignment(Name::new("odd")));
    }
}

#[test]
fn room_to_align_counts_toward_the_limit() {
    let aligned = |align: u64| vec![defining("huge", Contents::Zeroed(0, align))];
    assert!(link_on(1, aligned(1 << 41)).is_ok());

    // The item's slot would fit, but Linux needs as much again to align the file.
    assert_fails(aligned(1 << 42), Error::TooLarge);
    assert_fails(aligned(1 << 63), Error::TooLarge);
}

#[test]
fn zeros_count_toward_the_limit() {
    assert_fails(
        vec![defining(
            "vast",
            Contents::Zeroed(limits::MAX_IMAGE_BYTES, 1)
        )],
        Error::TooLarge,
    );
}

#[test]
fn only_code_that_cant_have_stubs_needs_a_small_executable() {
    let vast = || define("vast", Contents::Zeroed(1 << 39, 1));
    let pointer = define("pointer", points_into(symbol("vast")));
    let jump = define("jump", jumps_to(symbol("vast")));
    assert!(link_on(1, vec![object_of(vec![vast(), pointer, jump])]).is_ok());

    let into_rsp = Code::new(
        vec![0x48, 0x8D, 0x25, 0, 0, 0, 0],
        vec![Relocation::new(0, Field::Address(4), symbol("vast"))],
    );
    assert_fails(
        vec![object_of(vec![
            vast(),
            define("lea", Contents::Code(into_rsp))
        ])],
        Error::TooFar(Name::new("lea")),
    );
}

#[test]
fn nothing_defines_the_start() {
    let linked = link::link(&[], &Pool::new(1));
    assert!(matches!(linked, Err(Error::NoStart)));
}
