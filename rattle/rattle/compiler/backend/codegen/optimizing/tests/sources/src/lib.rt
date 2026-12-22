// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a program from its text at O3, over `core`, and tells what fell back.

use base::ItemId;
use codegen::{Declarations, Header, Named, Neighbors, ProvedBackend, Scratch, Unit, draft_piece};
use driver::Session;
use engine::Mode;
use fallback::{Fallback, describe_all};
use files::{Disk, Files, Memory};
use limits::{CompilationConfig, EffortConfig};
use mir_library::Bodies;
use mir_optimizer::Outgrown;
use o3_worker::Worker;
use backend::{
    Config, Program, Scope, compile_crate_noting, rewrite_crate, rewrite_crate_by, take_outgrown,
};
use pool::Pool;
use program_corpus::{budget, worker};
use resolve::Interface;
use std::sync::Arc;

/// From a test's folder, such as `compiler/backend/codegen/optimizing/tests/notes`.
const CORE: &str = "../../../../../../library/core/src/lib.rt";

const ROOT: &str = "./main.rt";

#[derive(Drop)]
pub struct Builder {
    pool: Pool,
    workers: Vec<Worker>,
    interface: Interface,
    layouts: Arc<Unit>,
    /// Those of `core`, and while a program is built, those of the program before them.
    bodies: Vec<Bodies>,
    units: Vec<Unit>,
}

impl Builder {
    pub fn new(threads: usize) -> Builder {
        let pool = Pool::new(threads);
        let mut session = open("core", Vec::new(), &[], &Disk, CORE, &pool);
        let interface = session.interface(&pool).ok().expect("core resolves");
        let layouts = session
            .codegen_interface(&pool)
            .ok()
            .expect("it has layouts");
        let bodies = session.bodies(&pool).ok().expect("it compiles");
        Builder {
            workers: (0..threads).map(|_| worker()).collect(),
            pool,
            interface,
            layouts,
            units: vec![unit_of(&bodies)],
            bodies: vec![bodies],
        }
    }

    /// The notes of a build of the whole program.
    pub fn whole(&mut self, source: &str) -> Vec<String> {
        self.executable(source).1
    }

    /// The bytes of the whole program, and the notes of its build.
    pub fn executable(&mut self, source: &str) -> (Vec<u8>, Vec<String>) {
        self.add(source);
        let program = Program {
            crates: &self.units,
            hints: &self.bodies,
            assembly: &[],
            main: ItemId::root("app").child("main"),
            limits: CompilationConfig::default(),
            runtime: codegen::runtime_config(),
        };
        let config = Config::o3(Scope::WholeProgram);
        let built = backend::build(program, config, &mut self.workers, &self.pool);
        self.remove();

        let built = built.expect("it builds");
        assert!(built.retries.is_empty(), "the first try fits");
        (built.bytes.to_vec(), describe_all(&built.fallbacks))
    }

    /// The notes of a build of the program's own crate.
    pub fn own_crate(&mut self, source: &str) -> Vec<String> {
        self.add(source);
        let mut outgrown = Outgrown::none();
        let mut fallbacks = self.compile_own(&outgrown);
        let mut notes = take_outgrown(&mut fallbacks, &mut outgrown);
        if !notes.is_empty() {
            fallbacks = self.compile_own(&outgrown);
            take_outgrown(&mut fallbacks, &mut outgrown);
        }
        self.remove();
        fallbacks.append(&mut notes);
        describe_all(&fallbacks)
    }

    fn compile_own(&mut self, outgrown: &Outgrown) -> Vec<Fallback> {
        let (id, limits) = (ItemId::root("app"), CompilationConfig::default());
        let profile = Worker::profile_of(&self.workers);
        let rewrite = rewrite_crate_by(
            id,
            &self.bodies,
            limits,
            budget(),
            &profile,
            outgrown,
            &self.pool,
        );
        let rewrite = rewrite.expect("there is a crate");
        let mut fallbacks = Vec::new();
        let pieces = compile_crate_noting(
            &self.bodies,
            &rewrite,
            false,
            &mut fallbacks,
            &mut self.workers,
            &self.pool,
        );
        pieces.expect("it compiles");
        fallbacks
    }

    /// Gives the backend each function of the program's own crate, as the MIR optimizer left it.
    pub fn each_function<B: ProvedBackend>(&mut self, source: &str, backend: &mut B) {
        self.add(source);
        let (id, limits) = (ItemId::root("app"), CompilationConfig::default());
        let rewrite = rewrite_crate(id, &self.bodies, limits, budget(), &self.pool);
        let rewrite = rewrite.expect("there is a crate");
        let mut declared = Vec::new();
        for unit in &self.units {
            declared.extend(unit.declarations());
        }
        let neighbors = NoHeaders(Declarations::new(&declared, limits, &self.pool));

        let mut scratch = Scratch::new();
        for old in self.units[0].functions() {
            let new = rewrite.changed().iter().find(|it| it.id() == old.id());
            let unit = Unit::new(vec![new.unwrap_or(old).clone()], Vec::new());
            let draft = draft_piece(Arc::new(unit), &neighbors, backend, &mut scratch);
            assert!(draft.is_ok(), "it compiles");
        }
        self.remove();
    }

    fn add(&mut self, source: &str) {
        let mut files = Memory::new();
        files.insert(ROOT, String::from(source).into_bytes());
        let (interfaces, layouts) = (vec![self.interface.clone()], [self.layouts.clone()]);
        let mut session = open("app", interfaces, &layouts, &files, ROOT, &self.pool);
        let bodies = session.bodies(&self.pool).ok().expect("it compiles");
        self.units.insert(0, unit_of(&bodies));
        self.bodies.insert(0, bodies);
    }

    fn remove(&mut self) {
        self.units.remove(0);
        self.bodies.remove(0);
    }
}

/// Only a call of a generic function needs its header.
#[derive(Drop)]
struct NoHeaders(Declarations);

impl Neighbors for NoHeaders {
    fn declarations(&self) -> &Declarations {
        &self.0
    }

    fn callees(&self, _unit: &Unit) -> &[ItemId] {
        &[]
    }

    fn header(&self, _id: ItemId) -> Option<&Header> {
        None
    }
}

fn open<F: Files + Send + Sync>(
    name: &str,
    interfaces: Vec<Interface>,
    layouts: &[Arc<Unit>],
    files: &F,
    root: &str,
    pool: &Pool,
) -> Session {
    let mut session = Session::new(
        Mode::OneShot,
        name,
        CompilationConfig::default(),
        EffortConfig::default(),
        interfaces,
        layouts,
    );
    assert!(session.load(files, root, pool).is_ok(), "it can be read");
    session
}

fn unit_of(bodies: &Bodies) -> Unit {
    let (mut functions, mut declarations) = (Vec::new(), Vec::new());
    for it in bodies.functions() {
        let source = it.source.as_ref().expect("it has a body");
        functions.push(Named::new(it.id, it.name.clone(), source.function.clone()));
    }
    for it in bodies.declarations() {
        declarations.push(Named::new(it.id, it.name.clone(), it.declaration.clone()));
    }
    Unit::new(functions, declarations)
}
