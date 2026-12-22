// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles each form of statement on vectors by O3, into the folder that the argument names. `runs`
//! says that each program has to agree with the interpreter. A second argument asks for every choice.

mod cases;
mod driver;
mod forms;
mod patterns;
mod pools;
mod writer;

use base::ItemId;
use cases::{Case, Style};
use driver::{FIRST_CASE, program};
use interpreter::Outcome;
use layout::Layouts;
use mir::Function;
use o3::{Declined, Options, Tables};
use test_programs::{Backend, executable, interpret, save};
use writer::ROOM_BITS;
use x64_backend::{Compiled, Signatures};

#[derive(Drop)]
struct O3<'c> {
    tables: &'static mut Tables,
    cases: &'c [Case],
    compiled: u64,
    bytes: u64,
    declined: Vec<(usize, Declined)>,
}

impl<'c> Backend for O3<'c> {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        let number = (id.to_bits() >> ROOM_BITS).checked_sub(FIRST_CASE)? as usize;
        let (at, is_entry) = (number / 2, number % 2 == 0);
        // So each backend calls the other's code with vectors, and O3 its own.
        if is_entry && matches!(self.cases[at].style, Style::Passed(_)) {
            return None;
        }

        let options = Options::usual();
        match o3::compile(id, function, layouts, signatures, options, self.tables) {
            Ok(compiled) => {
                self.compiled += 1;
                self.bytes += compiled.code.bytes().len() as u64;
                Some(compiled)
            }
            Err(reason) => {
                self.declined.push((at, reason));
                None
            }
        }
    }
}

fn main() {
    let (mut tables, has_every_choice) = (zeroed(), std::env::args().nth(2).is_some());
    for form in forms::FORMS {
        let cases = forms::cases(form, has_every_choice);
        let Some(hashes) = expected(&cases) else {
            println!("{}: the interpreter stops", form);
            continue;
        };

        let mut backend = O3 {
            tables,
            cases: &cases,
            compiled: 0,
            bytes: 0,
            declined: Vec::new(),
        };
        save(
            form,
            executable(&program(&cases, Some(&hashes)), true, &mut backend),
        );

        let (compiled, declined) = (backend.compiled, backend.declined.len());
        println!("{}: compiled {} declined {}", form, compiled, declined);
        eprintln!("{}: {} bytes", form, backend.bytes);
        name_declined(&cases, &backend.declined);
        let O3 { tables: back, .. } = backend;
        tables = back;
    }
}

/// One of each kind, with their number.
fn name_declined(cases: &[Case], declined: &[(usize, Declined)]) {
    let mut kinds: Vec<(String, usize, u64)> = Vec::new();
    for &(at, reason) in declined {
        let kind = format!("{:?} {}", reason, cases[at].kind());
        match kinds.iter_mut().find(|it| it.0 == kind) {
            Some(found) => found.2 += 1,
            None => kinds.push((kind, at, 1)),
        }
    }
    for (kind, at, count) in &kinds {
        eprintln!("{} times {}, as {}", count, kind, cases[*at].name());
    }
}

/// Each case's hash.
fn expected(cases: &[Case]) -> Option<Vec<u64>> {
    let mut options = interpreter::Options::new();
    options.limits.max_interpreted_steps = u64::MAX;
    let run = interpret(&program(cases, None), &options);
    if run.outcome() != Outcome::Returned(0) {
        eprintln!("{}", run);
    }

    let (mut hashes, mut records) = (Vec::new(), run.stdout().chunks(8));
    for at in 0..cases.len() {
        if cases[at].leader != at {
            let shared = hashes[cases[at].leader];
            hashes.push(shared);
            continue;
        }
        let Some(bytes) = records.next() else {
            eprintln!("in {}", cases[at].name());
            return None;
        };
        let mut hash = 0u64;
        for &byte in bytes.iter().rev() {
            hash = hash << 8 | byte as u64;
        }
        hashes.push(hash);
    }
    Some(hashes)
}

fn zeroed() -> &'static mut Tables {
    Box::leak(Box::new(
        o3_worker::zeroed::tables().expect("room for the tables"),
    ))
}
