// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The programs of `tests/programs`, `samples` and a few other folders, through the front end.

use crate::Program;
use base::ItemId;
use codegen::Unit;
use driver::Session;
use engine::Mode;
use files::Disk;
use limits::{CompilationConfig, EffortConfig};
use mir_library::Bodies;
use pool::Pool;
use resolve::Interface;
use std::sync::Arc;

/// From a test's folder, such as `compiler/backend/build/tests/executables/floor`.
const TOP: &str = "../../../../../..";

const PROVED: &str = "tests/programs";

const SAMPLES: &str = "compiler/driver/tests/programs/samples";

/// Each has its name, the folder of its `main`, and those of its libraries from the lowest up. A
/// crate uses `core` and the crate just below it.
const PROGRAMS: [(&str, &str, &[&str]); 10] = [
    ("cancel", "cancel", &[]),
    ("cat", "cat", &[]),
    ("counter", "counter", &[]),
    ("dekker", "dekker", &[]),
    ("quadratic", "quadratic", &["quadratic/roots"]),
    ("queue", "queue/app", &["queue/tasks", "queue/tree"]),
    ("separate", "separate/c", &["separate/a", "separate/b"]),
    ("solve", "quadratic/solve", &["quadratic/roots"]),
    ("triples", "triples", &[]),
    ("vec", "vec/app", &["vec/vec"]),
];

/// `writers` only has those of `std`.
const WITH_THREAD_LOCALS: [(&str, &str, &[&str]); 3] = [
    ("layouts", "destructors/layouts", &[]),
    ("local", "local", &[]),
    ("writers", "writers", &["vec/vec"]),
];

const LARGER: [&str; 4] = ["calculator", "ledger", "pipeline", "routes"];

/// `workers` only builds over the stand-in for `std`.
const FIXED: [&str; 5] = ["calculator", "ledger", "pipeline", "routes", "workers"];

const STACK: &str = "tests/language/futures/stack";

const DEEP: [&str; 4] = ["dyn_call", "large_buffer", "recursion", "wide_integer"];

/// The crates that use `std` too.
const USE_STD: [&str; 27] = [
    "calculator/app",
    "calculator/library",
    "cat",
    "collections",
    "counter",
    "dekker",
    "destructors/layouts",
    "hidden/app",
    "hidden/shapes",
    "ledger/app",
    "ledger/library",
    "local",
    "pipeline/app",
    "pipeline/library",
    "pointing",
    "quadratic/solve",
    "queue/app",
    "queue/tasks",
    "queue/tree",
    "routes/app",
    "routes/library",
    "separate/c",
    "vec/app",
    "vec/vec",
    "workers/app",
    "workers/library",
    "writers",
];

/// What a program has for `std`.
#[derive(Clone, Copy)]
enum Host {
    Real,
    /// `samples/host`
    StandIn,
}

#[derive(Drop)]
struct Compiled {
    interface: Interface,
    layouts: Arc<Unit>,
    bodies: Bodies,
}

/// Leaves out a program that doesn't compile.
pub fn written(pool: &Pool) -> Vec<Program> {
    let mut programs = Vec::new();
    for (name, main, libraries) in PROGRAMS {
        programs.extend(program(name, PROVED, main, libraries, pool));
    }
    programs
}

/// The same, for some that have thread locals.
pub fn with_thread_locals(pool: &Pool) -> Vec<Program> {
    let mut programs = Vec::new();
    for (name, main, libraries) in WITH_THREAD_LOCALS {
        programs.extend(program(name, PROVED, main, libraries, pool));
    }
    programs
}

/// Those of `samples`, which have no proofs.
pub fn larger(pool: &Pool) -> Vec<Program> {
    samples(&LARGER, Host::Real, pool)
}

/// Those and one more over a stand-in for `std`, so that only `core` changes beneath them.
pub fn fixed(pool: &Pool) -> Vec<Program> {
    samples(&FIXED, Host::StandIn, pool)
}

fn samples(names: &[&str], host: Host, pool: &Pool) -> Vec<Program> {
    let mut programs = Vec::new();
    for &name in names {
        let (main, library) = (format!("{name}/app"), format!("{name}/library"));
        programs.extend(program_on(host, name, SAMPLES, &main, &["collections", &library], pool));
    }
    programs
}

/// Those that need much of the stack. Each is one file, which uses only `core`.
pub fn deep(pool: &Pool) -> Vec<Program> {
    let mut programs = Vec::new();
    for name in DEEP {
        programs.extend(over_core(name, &format!("{TOP}/{STACK}/{name}.rt"), pool));
    }
    programs
}

/// One whose tree of instances is too large to look through.
pub fn cold(pool: &Pool) -> Option<Program> {
    let folder = "compiler/backend/passes/quick-specialize/tests/cold/sample";
    over_core("cold", &format!("{TOP}/{folder}/tree.rt"), pool)
}

fn over_core(name: &str, root: &str, pool: &Pool) -> Option<Program> {
    let core = compile("core", &format!("{TOP}/library/core/src/lib.rt"), &[], pool)?;
    let app = compile("app", root, &[&core], pool)?;
    let mut program = Program::new(name, ItemId::root("app").child("main"));
    for (own, Compiled { bodies, .. }) in [("app", app), ("core", core)] {
        program.add_below(own, bodies)?;
    }
    Some(program)
}

/// `samples/blank`, which is one crate that stands in for `core`.
pub fn without_core(pool: &Pool) -> Option<Program> {
    alone("blank", &format!("{SAMPLES}/blank"), pool)
}

pub fn with_kernel(pool: &Pool) -> Option<Program> {
    alone(
        "kernel",
        "compiler/backend/build/tests/executables/beside/sample",
        pool,
    )
}

/// One that stands in for `core` too, and updates atomic words.
pub fn fetches(pool: &Pool) -> Option<Program> {
    alone(
        "fetches",
        "compiler/backend/codegen/quick/tests/fetches/sample",
        pool,
    )
}

fn alone(name: &str, folder: &str, pool: &Pool) -> Option<Program> {
    let root = format!("{TOP}/{folder}/src/main.rt");
    let Compiled { bodies, .. } = compile("app", &root, &[], pool)?;
    let mut program = Program::new(name, ItemId::root("app").child("main"));
    program.add_below("app", bodies)?;
    Some(program)
}

/// One that calls a method through a `dyn`, at two types.
pub fn exposed(pool: &Pool) -> Option<Program> {
    program("exposed", "compiler/backend/tests", "exposed", &[], pool)
}

/// One that points to another crate's generic function, at several types.
pub fn pointing(pool: &Pool) -> Option<Program> {
    let base = "compiler/backend/build/tests/executables/copies/samples";
    program("pointing", base, "pointing", &["codes"], pool)
}

/// One that does so only in a function that never runs.
pub fn uncalled(pool: &Pool) -> Option<Program> {
    let base = "compiler/backend/build/tests/executables/copies/samples";
    program("uncalled", base, "uncalled", &["codes"], pool)
}

/// Those that make a `dyn` of a type with many parts.
pub fn with_many_parts(pool: &Pool) -> Vec<Program> {
    let (mut programs, base) = (
        Vec::new(),
        "compiler/backend/build/tests/executables/copies/samples",
    );
    for name in ["broad", "vast"] {
        programs.extend(program(name, base, name, &["trees"], pool));
    }
    programs
}

/// Those that would get a copy with too large a type, which never runs.
pub fn with_large_copies(pool: &Pool) -> Vec<Program> {
    let (mut programs, base) = (
        Vec::new(),
        "compiler/backend/passes/quick-specialize/tests/declared/samples",
    );
    for name in ["parameter", "body", "history", "value"] {
        programs.extend(program(name, base, name, &["levels"], pool));
    }
    programs
}

/// Those that open `dyn`s.
pub fn with_scopes(pool: &Pool) -> Vec<Program> {
    let (mut programs, base) = (
        Vec::new(),
        "compiler/backend/passes/quick-specialize/tests/declared/samples",
    );
    programs.extend(program(
        "hidden",
        "tests/language",
        "hidden/app",
        &["hidden/shapes"],
        pool,
    ));
    programs.extend(program("opened", base, "opened", &[], pool));
    programs
}

fn program(name: &str, base: &str, main: &str, libraries: &[&str], pool: &Pool) -> Option<Program> {
    program_on(Host::Real, name, base, main, libraries, pool)
}

fn program_on(
    host: Host,
    name: &str,
    base: &str,
    main: &str,
    libraries: &[&str],
    pool: &Pool,
) -> Option<Program> {
    let core = format!("{TOP}/library/core/src/lib.rt");
    let mut crates = vec![("core", compile("core", &core, &[], pool)?)];
    if USE_STD.contains(&main) || libraries.iter().any(|it| USE_STD.contains(it)) {
        for (own, root) in crates_of(host) {
            let compiled = compile(own, &root, &direct(&crates, true), pool)?;
            crates.push((own, compiled));
        }
    }
    for folder in libraries {
        let own = folder.rsplit_once('/').map_or(*folder, |(_, last)| last);
        let root = format!("{TOP}/{base}/{folder}/src/lib.rt");
        let compiled = compile(own, &root, &direct(&crates, USE_STD.contains(folder)), pool)?;
        crates.push((own, compiled));
    }
    let root = format!("{TOP}/{base}/{main}/src/main.rt");
    let app = compile(
        "app",
        &root,
        &direct(&crates, USE_STD.contains(&main)),
        pool,
    )?;
    crates.push(("app", app));

    let mut program = Program::new(name, ItemId::root("app").child("main"));
    while let Some((own, Compiled { bodies, .. })) = crates.pop() {
        program.add_below(own, bodies)?;
    }
    Some(program)
}

/// Each crate's name and root, from the lowest up.
fn crates_of(host: Host) -> Vec<(&'static str, String)> {
    let mut found = Vec::new();
    match host {
        Host::Real => {
            for own in ["os", "access", "heap", "global", "alloc", "std"] {
                found.push((own, format!("{TOP}/library/{own}/src/lib.rt")));
            }
        }
        Host::StandIn => found.push(("std", format!("{TOP}/{SAMPLES}/host/src/lib.rt"))),
    }
    found
}

/// The crates that the next one depends on.
fn direct<'a>(below: &'a [(&str, Compiled)], uses_std: bool) -> Vec<&'a Compiled> {
    let mut found = Vec::new();
    for (index, (name, it)) in below.iter().enumerate() {
        let is_used = match *name {
            "core" => true,
            "os" | "access" | "heap" | "global" | "alloc" | "std" => uses_std,
            _ => index + 1 == below.len(),
        };
        if is_used {
            found.push(it);
        }
    }
    found
}

fn compile(name: &str, root: &str, below: &[&Compiled], pool: &Pool) -> Option<Compiled> {
    let (mut interfaces, mut layouts) = (Vec::new(), Vec::new());
    for it in below {
        interfaces.push(it.interface.clone());
        layouts.push(it.layouts.clone());
    }

    let mut session = Session::new(
        Mode::OneShot,
        name,
        CompilationConfig::default(),
        EffortConfig::default(),
        interfaces,
        &layouts,
    );
    if session.load(&Disk, root, pool).is_err() {
        eprintln!("{root} can't be read");
        return None;
    }
    let compiled = outputs(&mut session, pool);
    if compiled.is_none() {
        eprintln!("{root} doesn't compile");
    }
    compiled
}

fn outputs(session: &mut Session, pool: &Pool) -> Option<Compiled> {
    let interface = session.interface(pool).ok()?;
    let layouts = session.codegen_interface(pool).ok()?;
    let bodies = session.bodies(pool).ok()?;
    Some(Compiled {
        interface,
        layouts,
        bodies,
    })
}
