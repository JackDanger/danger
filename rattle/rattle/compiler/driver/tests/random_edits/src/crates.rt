// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes three crates from one generated program. Each has some of its modules, and takes the others
//! from the crates below it.

use crate::edits::HEADERS;
use codegen::Unit;
use driver::Session;
use engine::Mode;
use files::{Disk, Files, Memory};
use limits::{CompilationConfig, EffortConfig};
use pool::Pool;
use resolve::Interface;
use std::sync::Arc;

/// The crates in the library's folder, each after those that it needs.
const LIBRARY: [&str; 7] = ["core", "os", "access", "heap", "global", "alloc", "std"];

pub const NAMES: [&str; 3] = ["bottom", "middle", "top"];

/// `paths` has the root first, and then the modules in order.
#[unconfined]
pub fn files_of(level: usize, paths: &[String]) -> Memory {
    let mut files = Memory::new();
    for index in 0..paths.len() {
        let text = read(&Disk, paths[index].as_str());
        let text = match (index, level) {
            (0, 0) => text.replace("mod module", "pub mod module"),
            (0, _) => upper_root(level, paths.len().saturating_sub(1)),
            _ => format!("{text}{HEADERS}"),
        };
        files.insert(paths[index].as_str(), text.into_bytes());
    }
    files
}

fn upper_root(level: usize, modules: usize) -> String {
    let below = if level == 1 { "bottom" } else { "middle" };
    let mut text = format!("pub use {below}::{{Error, Measure, mix}};\n");
    for index in 0..modules {
        text.push_str(&match index.wrapping_add(level) % 3 {
            0 => format!("use bottom::module{index};\n"),
            1 => format!("pub mod module{index};\n"),
            _ => format!("pub use {below}::module{index};\n"),
        });
    }
    text
}

pub fn read<F: Files>(files: &F, path: &str) -> String {
    let bytes = files.read(path).expect("the file is readable");
    String::from_utf8(bytes).ok().expect("the file is text")
}

pub fn open(mode: Mode) -> Vec<Session> {
    let mut sessions = Vec::new();
    for name in NAMES {
        // A larger batch would often rerun a stale item by luck.
        let mut session = Session::new(
            mode,
            name,
            CompilationConfig::default(),
            EffortConfig::default(),
            Vec::new(),
            &[],
        );
        session.batch_each_item();
        sessions.push(session);
    }
    sessions
}

/// Everything that a build makes, up to the first crate that has no interface.
#[derive(Drop)]
pub struct Build {
    interfaces: Vec<Interface>,
    codegen_interfaces: Vec<Arc<Unit>>,
    pub(crate) bytes: Vec<u8>,
    pub(crate) errors: String,
}

impl Build {
    #[unconfined]
    pub fn of_library(folder: &str, pool: &Pool) -> Build {
        let mut build = Build {
            interfaces: Vec::new(),
            codegen_interfaces: Vec::new(),
            bytes: Vec::new(),
            errors: String::new(),
        };
        for name in LIBRARY {
            let mut session = Session::new(
                Mode::OneShot,
                name,
                CompilationConfig::default(),
                EffortConfig::default(),
                Vec::new(),
                &[],
            );
            let path = format!("{folder}/{name}/src/lib.rt");
            assert!(session.load(&Disk, path.as_str(), pool).is_ok());
            assert!(build.add_interfaces(&mut session, pool).is_ok());
        }
        build
    }

    pub fn new(
        library: &Build,
        sessions: &mut [Session],
        files: &[Memory],
        root: &str,
        pool: &Pool,
    ) -> Build {
        let mut build = Build {
            interfaces: library.interfaces.clone(),
            codegen_interfaces: library.codegen_interfaces.clone(),
            bytes: Vec::new(),
            errors: String::new(),
        };
        for level in 0..files.len() {
            let session = sessions.get_mut(level).expect("each crate has a session");
            assert!(session.load(&files[level], root, pool).is_ok());
            if let Err(errors) = build.add_interfaces(session, pool) {
                build.errors.push_str(&errors);
                break;
            }
            build.add_object(session, pool);
        }
        build
    }

    fn add_interfaces(&mut self, session: &mut Session, pool: &Pool) -> Result<(), String> {
        session.set_interfaces(self.interfaces.clone());
        session.set_codegen_interfaces(&self.codegen_interfaces);
        let interface = session
            .interface(pool)
            .map_err(|errors| format!("{errors:?}"))?;
        self.bytes.append(&mut interface.to_bytes());
        self.interfaces.push(interface);

        let unit = session
            .codegen_interface(pool)
            .map_err(|errors| format!("{errors:?}"))?;
        self.bytes.append(&mut encoding::to_bytes::<Unit>(&unit));
        self.codegen_interfaces.push(unit);
        Ok(())
    }

    fn add_object(&mut self, session: &mut Session, pool: &Pool) {
        let object = match session.object(pool) {
            Ok(object) => object,
            Err(errors) => return self.errors.push_str(&format!("{errors:?}")),
        };

        // The two modes end their batches in different places.
        for batch in object.batches() {
            for definition in batch.definitions() {
                self.bytes.append(&mut encoding::to_bytes(definition));
            }
        }
        for import in object.imports() {
            self.bytes.append(&mut encoding::to_bytes(import));
        }
    }
}
