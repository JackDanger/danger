// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits to a dependency after which a session once differed from a clean build.

use driver::Session;
use engine::Mode;
use files::Memory;
use limits::{CompilationConfig, EffortConfig};
use pool::Pool;

const ROOT: &str = "src/lib.rt";

fn open(mode: Mode) -> Vec<Session> {
    let (limits, effort) = (CompilationConfig::default(), EffortConfig::default());
    let mut sessions = Vec::new();
    for name in ["low", "mid", "top"] {
        sessions.push(Session::new(mode, name, limits, effort, Vec::new(), &[]));
    }
    sessions
}

/// Each crate depends on those before it. This gives all their interfaces, bodies and imports.
fn build(sessions: &mut [Session], texts: &[&str]) -> Result<Vec<u8>, String> {
    let pool = Pool::new(1);
    let (mut interfaces, mut units, mut bytes) = (Vec::new(), Vec::new(), Vec::new());
    for (session, text) in sessions.iter_mut().zip(texts.iter()) {
        let mut files = Memory::new();
        files.insert(ROOT, text.as_bytes().to_vec());
        session.set_interfaces(interfaces.clone());
        session.set_codegen_interfaces(&units);
        session.load(&files, ROOT, &pool).expect("it loads");

        let worded = |errors| format!("{errors:?}");
        let interface = session.interface(&pool).map_err(worded)?;
        bytes.append(&mut interface.to_bytes());
        interfaces.push(interface);
        units.push(session.codegen_interface(&pool).map_err(worded)?);
        bytes.append(&mut encoding::to_bytes(&session.bodies(&pool).map_err(worded)?));
        for import in session.object(&pool).map_err(worded)?.imports() {
            bytes.append(&mut encoding::to_bytes(import));
        }
    }
    Ok(bytes)
}

/// Also checks that the sessions give a clean build's results.
fn compiles(sessions: &mut [Session], texts: &[&str]) -> bool {
    let clean = build(&mut open(Mode::OneShot), texts);
    assert_eq!(build(sessions, texts), clean);
    clean.is_ok()
}

#[test]
fn a_definition_follows_its_declaration() {
    let mut sessions = open(Mode::Incremental);
    let top = "#[unsafe(defines(low::next))] fn next(value: u8) -> u8 { value }";
    let same = "pub safe fn next(value: u8) -> u8;";
    for other in [
        "pub safe fn next(value: u16) -> u8;",
        "pub fn next(value: u8) -> u8;",
        "pub safe fn next(value: u8) -> u16;",
        "safe fn next(value: u8) -> u8;",
        "",
    ] {
        for (declared, is_defined) in [(same, true), (other, false)] {
            let low = format!("unsafe extern \"Rattle\" {{ {declared} }}");
            assert_eq!(compiles(&mut sessions, &[&low, "", top]), is_defined);
        }
    }
}

#[test]
fn a_crate_takes_over_no_function_from_below() {
    let mut sessions = open(Mode::Incremental);
    for ty in ["u8", "u16", "u8"] {
        let linked = format!("unsafe extern \"Rattle\" {{ pub safe fn next(value: {ty}); }}");
        assert!(compiles(&mut sessions, &[&linked, "pub fn f() {}"]));
    }
    for ty in ["u8", "u16", "u8"] {
        let foreign = format!("unsafe extern \"C\" {{ pub fn next(value: {ty}); }}");
        assert!(compiles(&mut sessions, &[&foreign, "pub fn f() {}"]));
    }
}

#[test]
fn a_declared_type_stays_above_those_below_it() {
    let mut sessions = open(Mode::Incremental);
    let top = "unsafe extern \"Rattle\" { pub type Top; }";
    for low in ["", "unsafe extern \"Rattle\" { pub type Low; }", ""] {
        assert!(compiles(&mut sessions, &[low, "", top]));
    }
}

#[test]
fn a_call_follows_the_declaration_in_its_own_crate() {
    let mut sessions = open(Mode::Incremental);
    for ty in ["u8", "u16", "u8"] {
        let declared = format!("unsafe extern \"Rattle\" {{ pub safe fn next(by: {ty}); }}");
        let low = format!("{declared} pub fn f() {{ next(1) }}");
        assert!(compiles(&mut sessions, &[&low]));
    }
}

#[test]
fn a_footprint_follows_the_types_that_it_holds() {
    let mid = "#[repr(C)] pub struct Holder { held: low::Held }";
    for low in [
        "pub struct Held { pub it: @ }",
        "#[repr(C)] pub struct Held { it: @ }",
        "pub struct Held { pub it: Inner } pub struct Inner { pub it: @ }",
        "#[repr(C)] pub struct Held { it: Inner } #[repr(C)] struct Inner { it: @ }",
    ] {
        let mut sessions = open(Mode::Incremental);
        for ty in ["u8", "u64", "u8"] {
            assert!(compiles(&mut sessions, &[&low.replace("@", ty), mid]));
        }
    }
}

#[test]
fn a_borrowed_constant_follows_what_private_fields_hold() {
    let low = "unsafe extern \"Rattle\" { pub type Unknown; }
        pub struct Held([Inner; 0]);
        struct Inner(@);
        pub const HELD: Held = Held([]);";
    let mid = "pub const BORROWED: &low::Held = &low::HELD;";

    let mut sessions = open(Mode::Incremental);
    for (ty, is_frozen) in [("u8", true), ("Unknown", false), ("u8", true)] {
        assert_eq!(compiles(&mut sessions, &[&low.replace("@", ty), mid]), is_frozen);
    }
}
