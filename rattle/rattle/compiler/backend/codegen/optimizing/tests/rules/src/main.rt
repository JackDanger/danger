// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rules of O3 that no test of a pass covers: a small function in `samples`, and a test of the code
//! that it has to give.

mod code;
mod comparisons;
mod expanded;
mod frames;
mod numbers;
mod registers;
mod steps;
mod wide;

use base::ItemId;
use code::Code;
use codegen::ProvedBackend;
use layout::Layouts;
use mir::Function;
use o3::{Options, Tables};
use o3_sources::Builder;
use x64_backend::{Compiled, Signatures};

/// The function's name, what its code has to be like, and the test of that.
type Rule = (&'static str, &'static str, fn(&Code) -> bool);

#[derive(Drop)]
struct Recorder {
    tables: Tables,
    compiled: Vec<(ItemId, Code)>,
}

impl ProvedBackend for Recorder {
    fn compile_proved<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        let (options, tables) = (Options::usual(), &mut self.tables);
        let made = o3::compile(id, function, layouts, signatures, options, tables).ok()?;
        let (allocated, last) = (&*tables.passes.back.allocated, &tables.emitter.code);
        let code = Code::of(allocated, last, made.code.bytes().len());
        self.compiled.push((id, code));
        Some(made)
    }
}

fn main() {
    let mut builder = Builder::new(1);
    let mut recorder = Recorder {
        tables: o3_worker::zeroed::tables().expect("room for the tables"),
        compiled: Vec::new(),
    };
    let samples = [
        ("steps", steps::RULES.as_slice()),
        ("numbers", numbers::RULES.as_slice()),
        ("comparisons", comparisons::RULES.as_slice()),
        ("registers", registers::RULES.as_slice()),
        ("frames", frames::RULES.as_slice()),
        ("expanded", expanded::RULES.as_slice()),
        ("wide", wide::RULES.as_slice()),
    ];
    for (sample, rules) in samples {
        let source = std::fs::read_to_string(&format!("samples/{sample}.rt")).expect("it is there");
        recorder.compiled.clear();
        builder.each_function(&source, &mut recorder);
        for rule in rules {
            check(rule, &recorder.compiled);
        }
    }
}

fn check((function, claim, holds): &Rule, compiled: &[(ItemId, Code)]) {
    let id = ItemId::root("app").child(function);
    match compiled.iter().find(|it| it.0 == id) {
        Some((_, code)) if holds(code) => println!("ok: {function}: {claim}"),
        Some((_, code)) => println!("FAILED: {function}: {claim} ({})", code.outline()),
        None => println!("FAILED: {function}: O3 declined it"),
    }
}
