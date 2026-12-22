// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A dependency's header that is ill formed, in a way that only the borrow checker's test sees.

use base::ItemId;
use driver::Session;
use engine::Mode;
use files::Memory;
use limits::{CompilationConfig, EffortConfig};
use pool::Pool;
use resolve::Interface;
use types::Variance;

const ROOT: &str = "src/lib.rt";

const LIBRARY: &str = "pub struct Sound(pub u8); pub struct Odd(pub u8); pub struct Both(pub Sound, pub Odd);
    pub fn take(_it: &Odd) {}";

fn files_with(text: &str) -> Memory {
    let mut files = Memory::new();
    files.insert(ROOT, text.as_bytes().to_vec());
    files
}

/// If it is damaged, `Odd` has a variance for a parameter that it lacks.
fn library(is_damaged: bool) -> Interface {
    let (pool, mut session) = (
        Pool::new(1),
        Session::new(
            Mode::OneShot,
            "low",
            CompilationConfig::default(),
            EffortConfig::default(),
            Vec::new(),
            &[],
        ),
    );
    assert!(session.load(&files_with(LIBRARY), ROOT, &pool).is_ok());
    assert!(session.check(&pool).is_ok());

    let mut definitions = session.take_definitions();
    if is_damaged
        && let Some(item) = definitions
            .items_mut()
            .find_mut(ItemId::root("low").child("Odd"))
    {
        item.set_variances(vec![Variance::Covariant]);
    }
    Interface::new(&definitions, &pool)
}

fn users(of: &[&str]) -> String {
    let mut text = String::new();
    for round in 0..48usize {
        for name in of {
            text.push_str(&format!("pub fn use{round}{name}(it: &low::{name}) {{}}\n"));
        }
    }
    text
}

fn open(mode: Mode, is_damaged: bool, text: &str, pool: &Pool) -> Session {
    let mut session = Session::new(
        mode,
        "app",
        CompilationConfig::default(),
        EffortConfig::default(),
        vec![library(is_damaged)],
        &[],
    );
    assert!(session.load(&files_with(text), ROOT, pool).is_ok());
    session
}

fn errors(session: &mut Session, pool: &Pool) -> String {
    match session.check(pool) {
        Ok(_) => String::new(),
        Err(errors) => format!("{errors:?}"),
    }
}

#[test]
fn the_errors_do_not_depend_on_threads_or_batches() {
    let (text, one, eight) = (users(&["Both", "Sound", "Odd"]), Pool::new(1), Pool::new(8));
    let expected = errors(&mut open(Mode::OneShot, true, &text, &one), &one);
    assert!(expected.contains("DamagedInterface"));
    for mode in [Mode::OneShot, Mode::Incremental] {
        assert_eq!(
            errors(&mut open(mode, true, &text, &eight), &eight),
            expected
        );
    }
}

#[test]
fn an_item_that_nothing_reaches_is_not_tested() {
    let pool = Pool::new(1);
    let mut session = open(Mode::OneShot, true, &users(&["Sound"]), &pool);
    assert_eq!(errors(&mut session, &pool), "");
}

#[test]
fn a_refused_function_is_checked_again_once_what_it_leads_to_is_mended() {
    let pool = Pool::new(1);
    let mut session = open(Mode::Incremental, true, &users(&["Both"]), &pool);
    assert!(errors(&mut session, &pool).contains("DamagedInterface"));

    session.set_interfaces(vec![library(false)]);
    assert_eq!(errors(&mut session, &pool), "");
}

#[test]
fn an_accepted_function_is_checked_again_once_what_it_leads_to_is_damaged() {
    let pool = Pool::new(1);
    let mut session = open(Mode::Incremental, false, &users(&["Both"]), &pool);
    assert_eq!(errors(&mut session, &pool), "");

    session.set_interfaces(vec![library(true)]);
    assert!(errors(&mut session, &pool).contains("DamagedInterface"));
}

#[test]
fn a_function_that_is_only_passed_on_is_tested_for_its_header() {
    let pool = Pool::new(1);
    let mut session = open(Mode::OneShot, true, "pub use low::take;", &pool);
    match session.codegen_interface(&pool) {
        Ok(_) => panic!("the interface is damaged"),
        Err(errors) => assert!(format!("{errors:?}").contains("DamagedInterface")),
    }
    let mut session = open(Mode::OneShot, false, "pub use low::take;", &pool);
    assert!(session.codegen_interface(&pool).is_ok());
}
