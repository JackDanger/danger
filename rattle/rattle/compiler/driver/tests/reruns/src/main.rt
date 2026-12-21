// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a chain of crates, moves to an edited copy in the same sessions, and prints what reran.

#![targets("x86_64-linux")]
#![total(derives)]

use base::ItemId;
use codegen::Unit;
use driver::{Key, Session};
use engine::Mode;
use files::Disk;
use limits::{CompilationConfig, EffortConfig};
use pool::Pool;
use resolve::Interface;
use std::process::ExitCode;
use std::sync::Arc;

const LIBRARY: [&str; 7] = ["core", "os", "access", "heap", "global", "alloc", "std"];

const CRATES: [(&str, &str); 3] = [
    ("a", "a/src/lib.rt"),
    ("b", "b/src/lib.rt"),
    ("c", "c/src/main.rt"),
];

#[unconfined]
fn main() -> ExitCode {
    let words: Vec<String> = std::env::args().collect();
    let [_, folder, before, after] = words.as_slice() else {
        eprintln!("usage: reruns LIBRARY FOLDER EDITED_FOLDER");
        return ExitCode::FAILURE;
    };

    let pool = Pool::new(1);
    let (mut library, mut units) = (Vec::new(), Vec::new());
    for name in LIBRARY {
        let mut session = Session::new(
            Mode::OneShot,
            name,
            CompilationConfig::default(),
            EffortConfig::default(),
            library.clone(),
            &units,
        );
        let root = format!("{folder}/{name}/src/lib.rt");
        assert!(session.load(&Disk, &root, &pool).is_ok());

        let (interface, layouts) = interfaces(&mut session, &pool);
        library.push(interface);
        units.push(layouts);
    }

    let mut crates = Vec::new();
    for (name, _) in CRATES {
        crates.push(Session::new(
            Mode::Incremental,
            name,
            CompilationConfig::default(),
            EffortConfig::default(),
            Vec::new(),
            &[],
        ));
    }
    build(&library, &units, &mut crates, before.as_str(), &pool);
    build(&library, &units, &mut crates, after.as_str(), &pool);

    println!("rechecked: {}", names(&crates, Pass::Check));
    println!("recompiled: {}", names(&crates, Pass::Compile));
    ExitCode::SUCCESS
}

#[unconfined]
fn build(
    library: &Vec<Interface>,
    units: &Vec<Arc<Unit>>,
    crates: &mut Vec<Session>,
    folder: &str,
    pool: &Pool,
) {
    let mut below: Option<(Interface, Arc<Unit>)> = None;

    for index in 0..crates.len() {
        let (mut dependencies, mut codegen) = (library.clone(), units.clone());
        if let Some((interface, layouts)) = below {
            dependencies.push(interface);
            codegen.push(layouts);
        }

        let session = crates.get_mut(index).expect("the crate has a session");
        let (_, root) = CRATES.get(index).copied().expect("the crate is listed");
        // This counts as an edit, so `executed` starts again even if nothing else has changed.
        session.set_codegen_interfaces(&[]);
        session.set_interfaces(dependencies);
        session.set_codegen_interfaces(&codegen);
        assert!(
            session
                .load(&Disk, &format!("{folder}/{root}"), pool)
                .is_ok()
        );
        session.object(pool).expect("the crate compiles");
        below = Some(interfaces(session, pool));
    }
}

fn interfaces(session: &mut Session, pool: &Pool) -> (Interface, Arc<Unit>) {
    let interface = session.interface(pool).expect("the crate compiles");
    (
        interface,
        session.codegen_interface(pool).expect("the crate compiles"),
    )
}

#[derive(Clone, Copy)]
enum Pass {
    Check,
    Compile,
}

/// The functions for which this pass ran.
fn names(crates: &[Session], pass: Pass) -> String {
    let mut text = String::new();
    for session in crates {
        for key in session.executed() {
            if let (Pass::Check, Key::Mir(id)) | (Pass::Compile, Key::Code(id)) = (pass, *key) {
                add_name(session, id, &mut text);
            }
        }
    }
    text
}

fn add_name(session: &Session, id: ItemId, text: &mut String) {
    for function in session.mir(id).expect("the batch was checked").functions() {
        if function.id() == id {
            text.push_str(&format!("{} ", function.name().as_str()));
        }
    }
}
