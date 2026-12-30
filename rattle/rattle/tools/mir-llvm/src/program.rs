use crate::decode;
use crate::mir::*;
use std::collections::{HashMap, HashSet};

/// A decoded unit, and the units it refers to if a file beside it lists them.
type Decoded = (Unit, Option<Unit>);

pub struct Program {
    pub functions: HashMap<ItemId, (String, Function)>,
    pub types: HashMap<ItemId, (String, TypeDefinition)>,
    pub impls: HashMap<ItemId, Impl>,
    pub impl_names: HashMap<ItemId, String>,
    pub statics: HashMap<ItemId, (String, Static)>,
    pub thread_locals: HashMap<ItemId, (String, ThreadLocal)>,
    pub foreign_symbols: HashMap<ItemId, String>,
    /// Each function's header from the `.references` file that `rattle mir` writes beside its MIR:
    /// one letter a parameter (`s` for `&T`, `u` for `&mut T`, `-` for any other) and the header,
    /// whose variables are the parameters' pointees.
    pub references: HashMap<ItemId, (String, Function)>,
    /// The functions the verdict's claim lists in `steps`: for each, the proof shows that a call
    /// moves its pointer within one live block (`keeps_steps` in Danger's `docs/proof-track.md`).
    pub steps: HashSet<ItemId>,
}

pub const INPUT_BYTES: ItemId = 2000;
pub const INPUT_BOUNDS: ItemId = 2001;
pub const INPUT_POINTERS: ItemId = 2002;

pub fn item_id(path: &[&str]) -> ItemId {
    let mut hash: u64 = 0xcbf29ce484222325;
    let mut mix = |byte: u8| hash = (hash ^ byte as u64).wrapping_mul(0x100000001b3);
    for segment in path {
        for &byte in segment.as_bytes() {
            mix(byte);
        }
        mix(0xff);
    }
    hash
}

impl Program {
    fn empty() -> Program {
        Program {
            functions: HashMap::new(),
            types: HashMap::new(),
            impls: HashMap::new(),
            impl_names: HashMap::new(),
            statics: HashMap::new(),
            thread_locals: HashMap::new(),
            foreign_symbols: HashMap::new(),
            references: HashMap::new(),
            steps: HashSet::new(),
        }
    }

    /// Each crate's MIR, as `rattle mir` writes it, with the `.references` file beside it if any.
    pub fn load(paths: &[String]) -> Result<Program, String> {
        let mut program = Program::empty();
        if paths.len() <= 4 {
            for path in paths {
                let beside = format!("{path}.references");
                if std::path::Path::new(&beside).exists() {
                    program.add_references(&beside)?;
                }
                let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
                program.add_unit(decode::unit(&bytes).map_err(|e| format!("{path}: {e}"))?);
            }
            return Ok(program);
        }
        let workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(paths.len());
        let chunk_size = paths.len().div_ceil(workers);
        let decoded: Vec<Result<Vec<Decoded>, String>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for chunk in paths.chunks(chunk_size) {
                handles.push(scope.spawn(move || -> Result<Vec<Decoded>, String> {
                    let mut out = Vec::with_capacity(chunk.len());
                    for path in chunk {
                        let beside = format!("{path}.references");
                        let refs = if std::path::Path::new(&beside).exists() {
                            let rbytes = std::fs::read(&beside).map_err(|e| format!("{beside}: {e}"))?;
                            Some(decode::unit(&rbytes).map_err(|e| format!("{beside}: {e}"))?)
                        } else {
                            None
                        };
                        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
                        let unit = decode::unit(&bytes).map_err(|e| format!("{path}: {e}"))?;
                        out.push((unit, refs));
                    }
                    Ok(out)
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for batch in decoded {
            for (unit, refs) in batch? {
                if let Some(ref_unit) = refs {
                    for (id, kinds, header) in ref_unit.functions {
                        program.references.insert(id, (kinds, header));
                    }
                }
                program.add_unit(unit);
            }
        }
        Ok(program)
    }

    /// The crates of a verdict's whole program, with the `.references` files of `rattle mir`.
    pub fn from_verdict(crates: Vec<Unit>, steps: Vec<ItemId>, references: &[String]) -> Result<Program, String> {
        let mut program = Program::empty();
        program.steps = steps.into_iter().collect();
        for path in references {
            program.add_references(path)?;
        }
        for unit in crates {
            program.add_unit(unit);
        }
        Ok(program)
    }

    fn add_references(&mut self, path: &str) -> Result<(), String> {
        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let unit = decode::unit(&bytes).map_err(|e| format!("{path}: {e}"))?;
        for (id, kinds, header) in unit.functions {
            self.references.insert(id, (kinds, header));
        }
        Ok(())
    }

    fn add_unit(&mut self, unit: Unit) {
        for (id, name, function) in unit.functions {
            self.functions.insert(id, (name, function));
        }
        for (id, name, declaration) in unit.declarations {
            match declaration {
                Declaration::Type(definition) => {
                    self.types.insert(id, (name, definition));
                }
                Declaration::Impl(implementation) => {
                    self.impl_names.insert(id, name);
                    self.impls.insert(id, implementation);
                }
                Declaration::ThreadLocal(local) => {
                    self.thread_locals.insert(id, (name, local));
                }
                Declaration::Static(item) => {
                    self.statics.insert(item.id, (name, item));
                }
            }
        }
        for name in unit.foreign {
            self.foreign_symbols.insert(item_id(&["extern", &name]), name);
        }
    }
}
