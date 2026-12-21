// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A session keeps the locations in its code up to date.

use driver::{Key, Session};
use engine::Mode;
use files::Memory;
use limits::{CompilationConfig, EffortConfig};
use pool::Pool;

const ROOT: &str = "
    #![dialect(Rust)]
    mod inner;
    pub mod panicking {
        pub enum Location { Unknown, At(&'static [u64; 32], u64) }
        pub fn failed_operator_at(reason: u8, file: &'static [u64; 32], number: u64) -> ! { loop {} }
    }
    #[track_caller] fn fail() -> ! { loop {} }
    #[macro_export] macro_rules! same { ($($token:tt)*) => { $($token)* }; }
#[macro_export] macro_rules! line { () => { builtin # line }; }
#[macro_export] macro_rules! log { () => { $crate::line!() }; }
";

fn open(mode: Mode) -> Session {
    let (limits, effort) = (CompilationConfig::default(), EffortConfig::default());
    Session::new(mode, "core", limits, effort, Vec::new(), &[])
}

/// Also checks that the session gives a clean build's MIR.
fn mir_with(session: &mut Session, inner: &str) -> Vec<u8> {
    mir_with_file(session, "src/inner.rt", inner)
}

fn mir_with_file(session: &mut Session, path: &str, inner: &str) -> Vec<u8> {
    let mut files = Memory::new();
    files.insert("src/lib.rt", ROOT.as_bytes().to_vec());
    files.insert(path, inner.as_bytes().to_vec());

    let clean = crate::edits::build(&mut open(Mode::OneShot), &files);
    assert_eq!(crate::edits::build(session, &files), clean);
    clean.expect("it compiles")
}

#[test]
fn a_location_follows_its_call() {
    let mut session = open(Mode::Incremental);
    for text in [
        "@fn f() { crate::fail() }",
        "fn f() { @fn g() { crate::fail() } }",
        "@fn f() { crate::same!(crate::fail()) }",
        "@crate::same! { fn f() { crate::fail() } }",
        "crate::same! { @crate::same! { fn f() { crate::fail() } } }",
        "@fn f() { crate::same! { struct S; } crate::fail() }",
    ] {
        let mut previous = Vec::new();
        for gap in ["", "\n", "\n ", "\n\n "] {
            let mir = mir_with(&mut session, &text.replace("@", gap));
            assert!(mir != previous);
            previous = mir;
        }
    }
}

#[test]
fn moving_lines_checks_only_the_later_functions_with_a_location() {
    let mut session = open(Mode::Incremental);
    let text = "fn a() { crate::fail() } @ fn b() {} fn c() { crate::fail() }";
    for gap in ["\n", "\n\n"] {
        mir_with(&mut session, &text.replace("@", gap));
    }

    let executed = session.executed().iter();
    assert_eq!(executed.filter(|key| matches!(key, Key::Mir(_))).count(), 1);
}

#[test]
fn a_location_follows_its_file() {
    let (mut session, text) = (open(Mode::Incremental), "fn f() { crate::fail() }");
    let before = mir_with_file(&mut session, "src/inner.rs", text);
    assert!(mir_with_file(&mut session, "src/inner/mod.rs", text) != before);
}

#[test]
fn a_location_has_room_for_far_lines_and_columns() {
    let (mut session, text) = (open(Mode::Incremental), "fn f() { crate::fail() }");
    let near = mir_with(&mut session, text);
    for gap in ["\n", " "] {
        let far = format!("{}{text}", gap.repeat(1 << 16));
        assert!(mir_with(&mut session, &far) != near);
    }
}

#[test]
fn a_long_path_loses_its_first_folders() {
    let mir_at = |first: &str, last: &str| {
        let path = format!("{first}/{}/{last}/leaf.rs", "a".repeat(240));
        let mut files = Memory::new();
        files.insert("src/lib.rt", ROOT.as_bytes().to_vec());
        let inner = format!("#[path = {path:?}] mod leaf;");
        files.insert("src/inner.rs", inner.into_bytes());
        let leaf = b"fn f() { crate::fail() }".to_vec();
        files.insert(&format!("src/{path}"), leaf);
        crate::edits::build(&mut open(Mode::OneShot), &files).expect("it compiles")
    };
    assert!(mir_at("first", "last") == mir_at("other", "last"));
    assert!(mir_at("first", "last") != mir_at("first", "else"));
}

#[test]
fn a_line_follows_its_call() {
    let mut session = open(Mode::Incremental);
    for text in [
        "@fn f() -> u32 { crate::line!() }",
        "@fn f() -> u32 { crate::log!() }",
        "@fn f() -> u32 { use crate::log as note; note!() }",
        "@const fn f() -> u32 { crate::log!() }",
        "fn f() { @fn g() -> u32 { crate::log!() } }",
        "@crate::same! { fn f() -> u32 { crate::log!() } }",
        "crate::same! { fn f() -> u32 { crate::same!(@crate::line!()) } }",
        "@fn f() -> u32 { crate::same! { struct S; } crate::log!() }",
    ] {
        let mut previous = Vec::new();
        for gap in ["", "\n", "\n\n"] {
            let mir = mir_with(&mut session, &text.replace("@", gap));
            assert!(mir != previous);
            previous = mir;
        }
    }
}

/// The second round's expansion is the same either way.
#[test]
fn a_line_follows_the_argument_that_a_macro_picks() {
    let mut session = open(Mode::Incremental);
    let text = "
        macro_rules! pick {
            ($a:expr, $b:expr) => {
                macro_rules! later { ($it:item) => { $it }; }
                later! { fn f() -> u32 { @ } }
            };
        }
        pick!(crate::line!(),
            crate::line!());
    ";
    let first = mir_with(&mut session, &text.replace("@", "$a"));
    assert!(mir_with(&mut session, &text.replace("@", "$b")) != first);
}

const CORE: &str = "
    #![dialect(Rust)]
    #[lang = \"prelude\"] pub mod prelude {}
    #[lang = \"copy\"] pub trait Copy {}
    pub mod panicking {
        pub enum Location { Unknown, At(&'static [u64; 32], u64) }
        pub fn failed_operator_at(reason: u8, file: &'static [u64; 32], number: u64) -> ! { loop {} }
        impl crate::Copy for Location {}
        pub const fn caller() -> Location { Location::Unknown }
    }
    #[macro_export] macro_rules! line { () => { builtin # line }; }
    #[track_caller] pub const fn here() -> panicking::Location { panicking::caller() }
";

fn with_root(text: &str) -> Memory {
    let mut files = Memory::new();
    files.insert("src/lib.rt", text.as_bytes().to_vec());
    files
}

fn over_core(mode: Mode) -> Session {
    let (mut core, pool) = (open(Mode::OneShot), Pool::new(1));
    core.load(&with_root(CORE), "src/lib.rt", &pool)
        .expect("it loads");
    let interface = core.interface(&pool).expect("it compiles");
    let unit = core.codegen_interface(&pool).expect("it compiles");

    let (limits, effort) = (CompilationConfig::default(), EffortConfig::default());
    let mut session = Session::new(mode, "app", limits, effort, vec![interface], &[unit]);
    session.batch_each_item();
    session
}

fn check_over_core(session: &mut Session, text: &str) {
    let root = format!("#![dialect(Rust)] use core::{{here, panicking::Location}}; {text}");
    let clean = crate::edits::build(&mut over_core(Mode::OneShot), &with_root(&root));
    assert_eq!(crate::edits::build(session, &with_root(&root)), clean);
    clean.expect("it compiles");
}

#[test]
fn a_value_follows_the_location_that_it_holds() {
    let mut session = over_core(Mode::Incremental);
    let of = "const fn of() -> Location { here() }";
    for text in [
        String::from("@static S: Location = here();"),
        String::from("@fn f() -> Location { const { here() } }"),
        String::from("@const C: Location = here(); fn f() -> Location { C }"),
        format!("static S: Location = of(); @{of}"),
        format!("fn f() -> Location {{ const {{ of() }} }} @{of}"),
        format!("const C: Location = of(); fn f() -> Location {{ C }} @{of}"),
        format!("static S: Location = A::of(); struct A; @impl A {{ {of} }}"),
        format!("static S: Location = of(); macro_rules! m {{ () => {{ {of} }}; }} @m! {{}}"),
        format!("static S: Location = T; static T: Location = of(); @{of}"),
    ] {
        for gap in ["", "\n", "\n ", "\n\n "] {
            check_over_core(&mut session, &text.replace("@", gap));
        }
    }
}

#[test]
fn a_body_that_asks_its_line_is_not_expanded_early() {
    let mut session = open(Mode::Incremental);
    let text = "fn a() -> u32 { crate::log!() } @ fn b() {} fn c() -> u32 { crate::log!() }";
    for gap in ["\n", "\n\n"] {
        mir_with(&mut session, &text.replace("@", gap));
    }
    assert!(session.expansions().is_empty());

    let executed = session.executed().iter();
    assert_eq!(executed.filter(|key| matches!(key, Key::Mir(_))).count(), 1);
}

#[test]
fn a_clause_on_main_takes_the_locations_away() {
    let mut session = over_core(Mode::Incremental);
    for clause in ["", "ensures { result ≡ result }", ""] {
        let main = format!("fn main() -> u8 {clause} {{ 0 }}");
        check_over_core(
            &mut session,
            &format!("fn f() -> Location {{ here() }} {main}"),
        );
    }
}

#[test]
fn a_value_follows_a_function_in_another_file() {
    for (ty, body) in [
        ("core::panicking::Location", "core::here()"),
        ("u32", "core::line!()"),
    ] {
        for user in [
            "static S: T = m::of();",
            "fn f() -> T { const { m::of() } }",
            "const C: T = m::of(); fn f() -> T { C } static S: T = C;",
        ] {
            let mut session = over_core(Mode::Incremental);
            let root = format!("#![dialect(Rust)] mod m; type T = {ty}; {user}");
            for gap in ["", "\n", "\n ", "fn a() {}\n\n", ""] {
                let (mut files, of) = (with_root(&root), format!("pub const fn of() -> {ty}"));
                files.insert("src/m.rt", format!("{gap}{of} {{ {body} }}").into_bytes());
                let clean = crate::edits::build(&mut over_core(Mode::OneShot), &files);
                assert_eq!(crate::edits::build(&mut session, &files), clean);
                clean.expect("it compiles");
            }
        }
    }
}
