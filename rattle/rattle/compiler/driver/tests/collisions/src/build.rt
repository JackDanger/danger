// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles and links a program in memory. An error is what the compiler would print.

use crate::program::{Program, file_of};
use base::ItemId;
use cli::{messages, render};
use codegen::{Named, Unit};
use driver::{Diagnostic, Session};
use engine::Mode;
use files::{Disk, Files};
use limits::{CompilationConfig, EffortConfig};
use mir_library::{Bodies, Visible};
use object::{Object, Symbol};
use pool::Pool;
use resolve::Interface;
use std::collections::HashSet;
use std::sync::Arc;

/// The outputs of some crates.
#[derive(Drop)]
pub struct Built {
    interfaces: Vec<Interface>,
    layouts: Vec<Arc<Unit>>,
    objects: Vec<Object>,
}

impl Built {
    /// Also adds the library's paths to `paths`, and what it offers the specializer to `exports`.
    pub fn library(
        folder: &str,
        paths: &mut Vec<String>,
        exports: &mut Vec<Bodies>,
        pool: &Pool,
    ) -> Built {
        let mut library = Built::empty();
        for name in ["core", "os", "access", "heap", "global", "alloc", "std"] {
            let mut session = Session::new(
                Mode::OneShot,
                name,
                CompilationConfig::default(),
                EffortConfig::default(),
                Vec::new(),
                &[],
            );
            let root = format!("{folder}/{name}/src/lib.rt");
            let built = library.compile(&mut session, &Disk, &root, pool);
            library.add(&built.expect("the library compiles"));

            paths.push(String::from(name));
            add_paths(&mut session, paths, pool);
            exports.push(bodies(&mut session, pool).export(Visible::Generic));
        }
        library
    }

    /// Compiles a program over this library, with a session for each of its crates.
    pub fn program(
        &self,
        program: &Program,
        sessions: &mut [Session],
        pool: &Pool,
    ) -> Result<Built, String> {
        let (files, mut own) = (program.files(), Built::empty());
        for (name, session) in program.crates.iter().zip(sessions.iter_mut()) {
            let mut below = Built::empty();
            below.add(self);
            if Some(name) == program.crates.last() {
                below.add(&own);
            }
            own.add(&below.compile(session, &files, &file_of(name), pool)?);
        }
        Ok(own)
    }

    /// Links a program with this library.
    pub fn link(&self, program: &Program, own: &Built, pool: &Pool) -> Result<Vec<u8>, String> {
        let (top, mut all) = (
            program.crates.last().expect("there is a crate"),
            Built::empty(),
        );
        all.add(self);
        all.add(own);

        let needed = link_prune::prune(&all.objects, vec![ItemId::root(top).child("main")], pool);
        let limits = CompilationConfig::default();
        let config = codegen::runtime_config();
        match codegen::link_program(needed, top, limits, config, pool) {
            Ok(executable) => Ok(executable.to_vec()),
            Err(error) => Err(messages::build_error(&error, &format!("{top}::main"))),
        }
    }

    /// Replaces the top crate's code with what a dev build makes of it, over crates that are already built.
    pub fn specialize(
        &mut self,
        program: &Program,
        sessions: &mut [Session],
        exports: &mut Vec<Bodies>,
        pool: &Pool,
    ) -> Result<(), String> {
        let (library_count, top) = (
            exports.len(),
            program.crates.last().expect("there is a crate"),
        );
        let mut own = Vec::new();
        for (name, session) in program.crates.iter().zip(sessions.iter_mut()) {
            if name == top {
                own.push(bodies(session, pool));
            } else {
                exports.push(bodies(session, pool).export(Visible::Generic));
            }
        }

        let policy = objects::Policy::with_exposed(objects::DEFAULT_FUEL);
        let limits = CompilationConfig::default();
        let outcome = objects::specialize_program(
            top,
            &own,
            exports.as_slice(),
            policy,
            limits,
            pool,
        );
        exports.truncate(library_count);

        match outcome {
            Ok(objects::Compiled { object, .. }) => {
                self.objects.pop();
                self.objects.push(object);
                Ok(())
            }
            Err(error) => Err(messages::build_error(&error, "main")),
        }
    }

    /// Those of the statics and recipes in its objects, some of which the backend makes up.
    pub fn data_ids(&self) -> Vec<ItemId> {
        let mut ids = Vec::new();
        for batch in self.objects.iter().flat_map(|it| it.batches()) {
            for definition in batch.definitions() {
                if let Symbol::Static(id) | Symbol::Recipe(id) = definition.symbol() {
                    ids.push(id);
                }
            }
        }
        ids
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = self.contents();
        for interface in &self.interfaces {
            bytes.append(&mut interface.to_bytes());
        }
        bytes
    }

    /// This leaves out the indexes in an interface's file, since `cut.sh` cuts their keys.
    pub fn contents(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        for (interface, layouts) in self.interfaces.iter().zip(self.layouts.iter()) {
            let read = Interface::from_bytes(interface.to_bytes()).expect("an interface decodes");
            bytes.append(&mut read.names_to_bytes());
            for item in read.items() {
                bytes.append(&mut encoding::to_bytes(item));
            }
            bytes.append(&mut encoding::to_bytes::<Unit>(layouts));
        }

        // The engine's two modes end their batches in different places.
        for object in &self.objects {
            for batch in object.batches() {
                for definition in batch.definitions() {
                    bytes.append(&mut encoding::to_bytes(definition));
                }
            }
        }
        bytes
    }

    fn empty() -> Built {
        Built {
            interfaces: Vec::new(),
            layouts: Vec::new(),
            objects: Vec::new(),
        }
    }

    fn add(&mut self, other: &Built) {
        self.interfaces.extend_from_slice(&other.interfaces);
        self.layouts.extend_from_slice(&other.layouts);
        for it in &other.objects {
            self.objects.push(Object::from_batches(it.batches().to_vec(), it.imports().to_vec()));
        }
    }

    /// Compiles a crate that depends on these.
    fn compile<F: Files + Send + Sync>(
        &self,
        session: &mut Session,
        files: &F,
        root: &str,
        pool: &Pool,
    ) -> Result<Built, String> {
        if let Err((path, error)) = session.load(files, root, pool) {
            return Err(messages::load_error(&path, &error));
        }
        session.set_interfaces(self.interfaces.clone());
        session.set_codegen_interfaces(&self.layouts);

        match outputs(session, pool) {
            Ok(built) => Ok(built),
            Err(errors) => Err(render::errors(session, &errors)),
        }
    }
}

fn outputs(session: &mut Session, pool: &Pool) -> Result<Built, Vec<Diagnostic>> {
    let (interface, layouts) = (session.interface(pool)?, session.codegen_interface(pool)?);
    check_distinct(&session.check(pool)?);
    Ok(Built {
        interfaces: vec![interface],
        layouts: vec![layouts],
        objects: vec![session.object(pool)?],
    })
}

/// A proof makes no object, so it isn't enough for the backend to refuse these.
fn check_distinct(mir: &[Arc<Unit>]) {
    let mut seen = HashSet::new();
    for id in mir.iter().flat_map(|unit| unit.ids()) {
        assert!(seen.insert(id), "the MIR repeats an id");
    }
}

fn bodies(session: &mut Session, pool: &Pool) -> Bodies {
    session.bodies(pool).expect("the crate has compiled")
}

pub fn open(program: &Program, mode: Mode) -> Vec<Session> {
    let mut sessions = Vec::new();
    for name in &program.crates {
        let mut session = Session::new(
            mode,
            name,
            CompilationConfig::default(),
            EffortConfig::default(),
            Vec::new(),
            &[],
        );
        if matches!(mode, Mode::Incremental) {
            // A larger batch would often rerun a stale item by luck.
            session.batch_each_item();
        }
        sessions.push(session);
    }
    sessions
}

/// Those of the crate's items, and of all that is in its MIR.
pub fn add_paths(session: &mut Session, paths: &mut Vec<String>, pool: &Pool) {
    for unit in &session.check(pool).unwrap_or(Vec::new()) {
        paths.extend(unit.functions().iter().map(path_of));
        paths.extend(unit.declarations().iter().map(path_of));
    }
    paths.extend(
        session
            .items()
            .added()
            .iter()
            .map(|it| String::from(it.path().as_str())),
    );
}

/// Its id, if it has none.
fn path_of<T>(it: &Named<T>) -> String {
    if it.name().as_str().contains("::") {
        String::from(it.name().as_str())
    } else {
        format!("{}", it.id().to_bits())
    }
}
