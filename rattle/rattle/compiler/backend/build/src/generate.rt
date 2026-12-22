// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The baseline and optimizing generators, and the link.

ghost { from Rattle.backend.specs.Internal use IsCodeOf };
ghost { from RattleLemmas.Results use IfOk };

use crate::fallbacks::{self, Crates, Crowded, Reported, SPARE_PLACES};
use crate::optimize::Optimized;
use crate::{Built, Config, Generator, Program};
use base::ItemId;
use codegen::{BuildError, ProvedBackend, Unit, executable_beside};
use fallback::{Cause, Loss};
use lanes::context;
use layout::Layouts;
use mir::Function;
use o3_worker::Worker;
use pool::Pool;
use x64_backend::{Compiled, Signatures};

pub(crate) fn executable<level l>(
    optimized: &Optimized<'_>,
    config: Config,
    program: Program<'_>,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> Result<Built, BuildError>
where
    l >= 1,
    logic l
    ensures { IfOk result λ it. IsCodeOf program optimized.now.units optimized.now.copies it.bytes }
{
    let crates = optimized.units.as_slice();
    let copies = optimized.copies.as_slice();
    let parts = lanes::parts_of(crates);
    let mut context = context::of_units(crates, program.limits, pool);
    if config.uses_copies() {
        context.use_copies(crate::exposed::usable(copies, &parts, program.limits));
    }

    let generator = config.generator();
    let mut backends = take(generator, workers);
    let code = lanes::whole_program(
        &parts,
        &crate::exposed::ids(copies),
        &context,
        &mut backends,
        pool,
    );
    let report = put_back(backends, workers);
    let pieces = code?;

    let assembly = beside::cloned(program.assembly);
    let Program {
        hints,
        main,
        limits,
        runtime,
        ..
    } = program;
    let (bytes, unlinked) = executable_beside(
        pieces, crates, copies, assembly, main, limits, runtime, pool,
    )?;

    let mut notes = fallbacks::of(
        &parts,
        &optimized.runs,
        Crates::Units(crates),
        hints,
        report.fallbacks,
        &report.crowded,
        pool,
    );
    fallbacks::add_undeclared(&optimized.runs, limits, &mut notes);
    Ok(Built {
        bytes,
        unlinked,
        offered: count_offered(generator, crates),
        optimized: report.optimized,
        rewrites: optimized.runs.len(),
        fallbacks: notes,
        retries: Vec::new(),
    })
}

fn count_offered(generator: Generator, crates: &[Unit]) -> usize {
    let mut count = 0usize;
    if let Generator::Optimizing = generator {
        for unit in crates {
            count = count.saturating_add(unit.functions().len());
        }
    }
    count
}

#[derive(Drop)]
pub(crate) struct Optimizing {
    worker: Worker,
    report: Report,
}

/// What the workers tell of the functions that they were offered.
#[derive(Drop)]
pub(crate) struct Report {
    pub optimized: usize,
    pub fallbacks: Vec<Reported>,
    pub crowded: Vec<Crowded>,
}

impl Report {
    fn new() -> Report {
        Report {
            optimized: 0,
            fallbacks: Vec::new(),
            crowded: Vec::new(),
        }
    }

    fn add(&mut self, id: ItemId, loss: Loss, cause: Cause) {
        self.fallbacks.push(Reported { id, loss, cause });
    }
}

impl ProvedBackend for Optimizing {
    fn compile_proved<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        match self.worker.compile(id, function, layouts, signatures) {
            Ok(compiled) => {
                self.report.optimized = self.report.optimized.saturating_add(1);
                if let Some((loss, cause)) = self.worker.unsimplified() {
                    self.report.add(id, loss, cause);
                }
                let spilled = self.worker.spilled() as usize;
                if spilled > SPARE_PLACES {
                    self.report.crowded.push(Crowded { id, spilled });
                }
                Some(compiled)
            }
            Err(declined) => {
                let cause = self.worker.cause_of(declined);
                self.report.add(id, Loss::OnePass, cause);
                None
            }
        }
    }
}

/// With none, the baseline generator compiles every function.
pub(crate) fn take(generator: Generator, workers: &mut Vec<Worker>) -> Vec<Optimizing> {
    let mut backends = Vec::new();
    if let Generator::Optimizing = generator {
        while let Some(worker) = workers.pop() {
            backends.push(Optimizing {
                worker,
                report: Report::new(),
            });
        }
    }
    backends
}

pub(crate) fn put_back(backends: Vec<Optimizing>, workers: &mut Vec<Worker>) -> Report {
    let mut all = Report::new();
    for backend in backends {
        let Optimizing { worker, mut report } = backend;
        all.optimized = all.optimized.saturating_add(report.optimized);
        all.fallbacks.append(&mut report.fallbacks);
        all.crowded.append(&mut report.crowded);
        workers.push(worker);
    }
    all
}
