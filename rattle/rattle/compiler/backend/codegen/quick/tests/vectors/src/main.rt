// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs on vectors by the flat backend, from MIR and from the specializer's code, into
//! the folder that the argument names. `runs` says that each has to agree with the interpreter.

mod beside;
mod checked;
mod floats;
mod harness;
mod lanes;
mod long;
mod methods;
mod mixed;
mod probes;
mod scan;
mod specialized;
mod woven;
mod writer;

use base::ItemId;
use harness::{Group, Tested, subject_id};
use layout::Layouts;
use mir::{Format, Function, IntTy};
use object::Code;
use std::collections::HashMap;
use tables::Slots;
use test_programs::{Backend, Fixed, Program, executable, samples, save};
use x64_backend::{Compiled, Signatures};

/// Generated programs from here on have every kind of vector.
const FIRST_SEED: u64 = 1;

const GENERATED: usize = 3;

#[derive(Clone, Copy)]
enum Way {
    Mir,
    Code,
}

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    way: Way,
    tested: Tested,
    /// What has been compiled from the specializer's code.
    done: HashMap<ItemId, Code>,
    compiled: HashMap<ItemId, Vec<u8>>,
}

impl Backend for Flat {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        let found = match self.way {
            Way::Code => Compiled {
                code: self.done.remove(&id)?,
                slots: Slots::new(),
            },
            Way::Mir if self.tested.has(id) && function.generics.parameter_count == 0 => {
                self.backend.compile(id, function, layouts, signatures)?
            }
            Way::Mir => return None,
        };
        self.compiled.insert(id, found.code.bytes().to_vec());
        Some(found)
    }
}

impl Way {
    fn name(self) -> &'static str {
        match self {
            Way::Mir => "mir",
            Way::Code => "code",
        }
    }

    /// Gives the code of what the flat backend compiled.
    fn save(self, name: &str, program: &Program, tested: Tested) -> HashMap<ItemId, Vec<u8>> {
        let mut flat = Flat {
            backend: flat::Backend::new(),
            way: self,
            tested,
            done: HashMap::new(),
            compiled: HashMap::new(),
        };
        let name = format!("{}-{}", self.name(), name);
        match self {
            Way::Mir => save(&name, executable(program, true, &mut flat)),
            Way::Code => {
                if let Some(program) = specialized::program(program, tested, &mut flat.done) {
                    save(&name, executable(&program, true, &mut flat));
                }
            }
        }
        std::mem::replace(&mut flat.compiled, HashMap::new())
    }
}

/// The first subjects are probes, this many for each way.
fn run(group: Group, probes: [usize; 2]) {
    let Some(program) = group.checked() else {
        return;
    };
    for way in [Way::Mir, Way::Code] {
        let compiled = way.save(&group.name, &program, Tested::OF_GROUP);
        let mut declined = 0;
        for index in 0..group.subjects.len() {
            let name = &group.subjects[index].0;
            match compiled.get(&subject_id(index)) {
                Some(code) if index < probes[way as usize] => {
                    scan::report(&format!("{} {}", way.name(), name), code)
                }
                Some(_) => {}
                None => {
                    eprintln!("{} declines {}", way.name(), name);
                    declined += 1;
                }
            }
        }
        for id in &group.wanted {
            declined += !compiled.contains_key(id) as usize;
        }
        let all = group.subjects.len() + group.wanted.len();
        println!("declined {} of {}", declined, all);
    }
}

fn main() {
    run(probes::probes(), [1, 1]);
    run(probes::wide_probes(), [4, 4]);
    run(methods::methods(), [0, 2]);
    run(lanes::lanes("8", 128, &[IntTy::U8, IntTy::I8]), [0, 0]);
    run(lanes::lanes("16", 128, &[IntTy::U16, IntTy::I16]), [0, 0]);
    run(lanes::lanes("32", 128, &[IntTy::U32, IntTy::I32]), [0, 0]);
    run(lanes::lanes("64", 128, &[IntTy::U64, IntTy::I64]), [0, 0]);
    run(lanes::lanes("half", 64, &[IntTy::U8, IntTy::I32]), [0, 0]);
    run(lanes::long_lanes("double"), [0, 0]);
    run(floats::floats("f32", Format::Binary32, &[4, 8, 16]), [0, 0]);
    run(floats::floats("f64", Format::Binary64, &[2, 4, 16]), [0, 0]);
    run(mixed::mixed(), [0, 0]);
    run(long::long(), [0, 0]);

    let tested = Tested {
        first: Fixed::Identity.id().to_bits(),
        first_called: Fixed::Pair.id().to_bits(),
    };
    for sample in samples(FIRST_SEED, GENERATED, 0) {
        for way in [Way::Mir, Way::Code] {
            let compiled = way.save(&sample.name, &sample.program, tested);
            eprintln!("compiled {}", compiled.len());
        }
    }
}
